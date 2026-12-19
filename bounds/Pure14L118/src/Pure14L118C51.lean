import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12704 : Forces 14 118 10 [1,5,0,0,0,0,8,2,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step12705 : Forces 14 118 10 [1,5,9,0,0,0,8,2,0,0,0,4,3] [] Required := by
  refine priced 9999 [(1176,p 0xdb6a94940a49c9a268a41842082102),(589,p 0x1b5494a46962108),(1176,p 0x5d52529162108)] ?_
  decide +kernel

theorem step44574 : Forces 14 118 12 [1,5,0,9,0,0,8,2,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step44575 : Forces 14 118 12 [1,5,11,9,0,0,8,2,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1b6d529281293913c62902946),(1,p 0xdaea94940949c89a2948)] ?_
  decide +kernel

theorem step83320 : Forces 14 118 13 [1,5,0,9,11,0,8,2,0,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step83321 : Forces 14 118 13 [1,5,12,9,11,0,8,2,0,0,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step83322 : Forces 14 118 13 [1,5,0,9,11,12,8,2,0,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step83323 : Forces 14 118 13 [1,5,0,9,11,0,8,2,12,0,0,4,3] [] Required := by
  refine priced 10002 [(507,p 0x36d9aa48d5205a8e4c9314418834518828c2),(218,p 0x36d94a48a520528e4c831441882c518828c2),(253,p 0xdae5292294822318a24418820c2),(363,p 0x6ca528398c24318818c2)] ?_
  decide +kernel

theorem step83324 : Forces 14 118 13 [1,5,0,9,11,0,8,2,0,12,0,4,3] [] Required := by
  refine priced 9998 [(361,p 0x366ad46cc4a0524e4c831441882c518828c2),(844,p 0x366ad454a4a0524e44831431882c418820c2),(120,p 0x1b356a2a5250252722318a2c418820c2)] ?_
  decide +kernel

theorem step131097 : Forces 14 118 14 [1,5,0,9,11,0,8,2,0,0,12,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step131098 : Forces 14 118 14 [1,5,13,9,11,0,8,2,0,0,12,4,3] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step131099 : Forces 14 118 14 [1,5,0,9,11,13,8,2,0,0,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x36b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131100 : Forces 14 118 14 [1,5,0,9,11,0,8,2,13,0,12,4,3] [] Required := by
  refine priced 10000 [(652,p 0xd9aa48d5205a8e4c9314418834518828c2),(435,p 0x294a22318a24318818c2),(435,p 0xa528318c24318818c2)] ?_
  decide +kernel

theorem step131101 : Forces 14 118 14 [1,5,0,9,11,0,8,2,0,13,12,4,3] [] Required := by
  refine priced 9999 [(482,p 0x6cc4a0524e4c831441882c518828c2),(602,p 0x54a4a04a4e44831431882c418820c2),(241,p 0x2a5250252722318a24418820c2)] ?_
  decide +kernel

theorem step83325 : Forces 14 118 13 [1,5,0,9,11,0,8,2,0,0,12,4,3] [] Required := by
  refine splitGap ?_ step131097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131098⟩, True.intro⟩, True.intro⟩, step131099⟩, True.intro⟩, True.intro⟩, step131100⟩, step131101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44576 : Forces 14 118 12 [1,5,0,9,11,0,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step83320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83321⟩, True.intro⟩, True.intro⟩, step83322⟩, True.intro⟩, True.intro⟩, step83323⟩, step83324⟩, step83325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44577 : Forces 14 118 12 [1,5,0,9,0,11,8,2,0,0,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step44578 : Forces 14 118 12 [1,5,0,9,0,0,8,2,11,0,0,4,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40b51caa6414834518828c2),(555,p 0x1b54a52489a294824418820c2),(278,p 0x1b294a1a294a1c318818c2),(278,p 0x2e529434529418c6)] ?_
  decide +kernel

theorem step44579 : Forces 14 118 12 [1,5,0,9,0,0,8,2,0,11,0,4,3] [] Required := by
  refine priced 10002 [(172,p 0x6cd5a8d9a940b49caa6414834518828c2),(259,p 0x6cd5a8a94940a49c9a231482c418820c2),(259,p 0x6cd5a8a94940a49c89e31482c418820c2),(517,p 0x6cd5a8a94940949c89e314824418820c2),(259,p 0x6cd5a8a94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step83326 : Forces 14 118 13 [1,5,0,9,0,0,8,2,0,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step83327 : Forces 14 118 13 [1,5,12,9,0,0,8,2,0,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step131102 : Forces 14 118 14 [1,5,0,9,12,0,8,2,0,0,11,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step131103 : Forces 14 118 14 [1,5,13,9,12,0,8,2,0,0,11,4,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step131104 : Forces 14 118 14 [1,5,0,9,12,13,8,2,0,0,11,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step131105 : Forces 14 118 14 [1,5,0,9,12,0,8,2,13,0,11,4,3] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step131106 : Forces 14 118 14 [1,5,0,9,12,0,8,2,0,13,11,4,3] [] Required := by
  refine priced 9999 [(482,p 0x6cc4a0524e4c831441882c518828c2),(602,p 0x54a4a04a4e44831431882c418820c2),(241,p 0x2a5250252722318a24418820c2)] ?_
  decide +kernel

theorem step83328 : Forces 14 118 13 [1,5,0,9,12,0,8,2,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step131102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131103⟩, True.intro⟩, True.intro⟩, step131104⟩, True.intro⟩, True.intro⟩, step131105⟩, step131106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83329 : Forces 14 118 13 [1,5,0,9,0,12,8,2,0,0,11,4,3] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step83330 : Forces 14 118 13 [1,5,0,9,0,0,8,2,12,0,11,4,3] [] Required := by
  refine priced 10004 [(667,p 0x1b354918a40a51c9a239482c518828c2),(2000,p 0x14a50d14a50e18c4),(1333,p 0x1a294a)] ?_
  decide +kernel

theorem step83331 : Forces 14 118 13 [1,5,0,9,0,0,8,2,0,12,11,4,3] [] Required := by
  refine priced 10002 [(556,p 0xb94940949c89e314824418820c2),(555,p 0xa94940949c89e314824418820c2),(556,p 0xa94940949c89a294824418820c2),(1111,p 0x25291a294a)] ?_
  decide +kernel

theorem step44580 : Forces 14 118 12 [1,5,0,9,0,0,8,2,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step83326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83327⟩, True.intro⟩, step83328⟩, step83329⟩, True.intro⟩, True.intro⟩, step83330⟩, step83331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23852 : Forces 14 118 11 [1,5,0,9,0,0,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44575⟩, True.intro⟩, step44576⟩, step44577⟩, True.intro⟩, True.intro⟩, step44578⟩, step44579⟩, step44580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12706 : Forces 14 118 10 [1,5,0,9,0,0,8,2,0,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step23852
  decide +kernel

theorem step44581 : Forces 14 118 12 [1,5,0,0,9,0,8,2,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44582 : Forces 14 118 12 [1,5,11,0,9,0,8,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x6db54a4a0524e4c831468a41842082102),(715,p 0x6db54a4a04a4e44731458a41842082102),(357,p 0xdaa99294063182108),(357,p 0xbaa99294063182108)] ?_
  decide +kernel

theorem step83332 : Forces 14 118 13 [1,5,0,11,9,0,8,2,0,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step83333 : Forces 14 118 13 [1,5,12,11,9,0,8,2,0,0,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step83334 : Forces 14 118 13 [1,5,0,11,9,12,8,2,0,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step83335 : Forces 14 118 13 [1,5,0,11,9,0,8,2,12,0,0,4,3] [] Required := by
  refine priced 10002 [(507,p 0x36d9aa48d5205a8e4c9314418834518828c2),(218,p 0x36d94a48a520528e4c831441882c518828c2),(253,p 0xdae5292294822318a24418820c2),(363,p 0x6ca528398c24318818c2)] ?_
  decide +kernel

theorem step83336 : Forces 14 118 13 [1,5,0,11,9,0,8,2,0,12,0,4,3] [] Required := by
  refine priced 9998 [(361,p 0x366ad46cc4a0524e4c831441882c518828c2),(844,p 0x366ad454a4a0524e44831431882c418820c2),(120,p 0x1b356a2a5250252722318a2c418820c2)] ?_
  decide +kernel

theorem step131107 : Forces 14 118 14 [1,5,0,11,9,0,8,2,0,0,12,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step131108 : Forces 14 118 14 [1,5,13,11,9,0,8,2,0,0,12,4,3] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step131109 : Forces 14 118 14 [1,5,0,11,9,13,8,2,0,0,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x36b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131110 : Forces 14 118 14 [1,5,0,11,9,0,8,2,13,0,12,4,3] [] Required := by
  refine priced 10000 [(652,p 0xd9aa48d5205a8e4c9314418834518828c2),(435,p 0x294a22318a24318818c2),(435,p 0xa528318c24318818c2)] ?_
  decide +kernel

theorem step131111 : Forces 14 118 14 [1,5,0,11,9,0,8,2,0,13,12,4,3] [] Required := by
  refine priced 9999 [(482,p 0x6cc4a0524e4c831441882c518828c2),(602,p 0x54a4a04a4e44831431882c418820c2),(241,p 0x2a5250252722318a24418820c2)] ?_
  decide +kernel

theorem step83337 : Forces 14 118 13 [1,5,0,11,9,0,8,2,0,0,12,4,3] [] Required := by
  refine splitGap ?_ step131107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131108⟩, True.intro⟩, True.intro⟩, step131109⟩, True.intro⟩, True.intro⟩, step131110⟩, step131111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44583 : Forces 14 118 12 [1,5,0,11,9,0,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step83332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83333⟩, True.intro⟩, True.intro⟩, step83334⟩, True.intro⟩, True.intro⟩, step83335⟩, step83336⟩, step83337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44584 : Forces 14 118 12 [1,5,0,0,9,11,8,2,0,0,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x36daa5250292712930d2c418820c2)] ?_
  decide +kernel

theorem step44585 : Forces 14 118 12 [1,5,0,0,9,0,8,2,11,0,0,4,3] [] Required := by
  refine priced 10000 [(333,p 0x6db35491aa40b51c992629134518828c2),(667,p 0x6db294914a40a51c990628d2c418820c2),(333,p 0x1b294a0c630b1c318818c2),(334,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step44586 : Forces 14 118 12 [1,5,0,0,9,0,8,2,0,11,0,4,3] [] Required := by
  refine priced 9998 [(172,p 0x6cd5a8d9a940b49c99062912c518828c2),(173,p 0x6cd5a8c96940a49c990628d2c518828c2),(689,p 0x6cd5a8a94940a49c890628d2c418820c2),(345,p 0x6cd5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step83338 : Forces 14 118 13 [1,5,0,0,9,0,8,2,0,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step83339 : Forces 14 118 13 [1,5,12,0,9,0,8,2,0,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step131112 : Forces 14 118 14 [1,5,0,12,9,0,8,2,0,0,11,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step131113 : Forces 14 118 14 [1,5,13,12,9,0,8,2,0,0,11,4,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step131114 : Forces 14 118 14 [1,5,0,12,9,13,8,2,0,0,11,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step131115 : Forces 14 118 14 [1,5,0,12,9,0,8,2,13,0,11,4,3] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step131116 : Forces 14 118 14 [1,5,0,12,9,0,8,2,0,13,11,4,3] [] Required := by
  refine priced 9999 [(482,p 0x6cc4a0524e4c831441882c518828c2),(602,p 0x54a4a04a4e44831431882c418820c2),(241,p 0x2a5250252722318a24418820c2)] ?_
  decide +kernel

theorem step83340 : Forces 14 118 13 [1,5,0,12,9,0,8,2,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step131112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131113⟩, True.intro⟩, True.intro⟩, step131114⟩, True.intro⟩, True.intro⟩, step131115⟩, step131116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83341 : Forces 14 118 13 [1,5,0,0,9,12,8,2,0,0,11,4,3] [] Required := by
  refine priced 10003 [(345,p 0x1b6cd4a05a4e252612929134618828c2),(345,p 0x6d7292812938d24418820c2),(1379,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step83342 : Forces 14 118 13 [1,5,0,0,9,0,8,2,12,0,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x14a50631848e18c4),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step83343 : Forces 14 118 13 [1,5,0,0,9,0,8,2,0,12,11,4,3] [] Required := by
  refine priced 10005 [(440,p 0xd9a940a49c99062912c518828c2),(769,p 0xa94940949c890628b2c418820c2),(220,p 0x4c94a088c628b1c318818c2),(109,p 0x63182108)] ?_
  decide +kernel

theorem step44587 : Forces 14 118 12 [1,5,0,0,9,0,8,2,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step83338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83339⟩, step83340⟩, True.intro⟩, step83341⟩, True.intro⟩, True.intro⟩, step83342⟩, step83343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23853 : Forces 14 118 11 [1,5,0,0,9,0,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44582⟩, step44583⟩, True.intro⟩, step44584⟩, True.intro⟩, True.intro⟩, step44585⟩, step44586⟩, step44587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12707 : Forces 14 118 10 [1,5,0,0,9,0,8,2,0,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step23853
  decide +kernel

theorem step12708 : Forces 14 118 10 [1,5,0,0,0,9,8,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(188,p 0xdb6d9a940d49c5a4c55344818840c2),(76,p 0xdb6d9a940c49c524c4d12c518828c2),(809,p 0x6db54a4a04a4e3cd24418820c2),(358,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step12709 : Forces 14 118 10 [1,5,0,0,0,0,8,2,9,0,0,4,3] [] Required := by
  refine priced 9999 [(769,p 0xdb66a922d4814a3934cf2c518828c2),(385,p 0x36a94a49134b24418818c2),(384,p 0x36a94a48f2c91c318818c2),(385,p 0x2108)] ?_
  decide +kernel

theorem step12710 : Forces 14 118 10 [1,5,0,0,0,0,8,2,0,9,0,4,3] [] Required := by
  refine priced 10001 [(310,p 0xd9ab517292814939344f2c518828c2),(388,p 0xd9ab517292814939144d2c418820c2),(310,p 0xd9ab517292814939144d24418820c2),(387,p 0xd9ab51529281493913cb24418820c2),(78,p 0xd9ab51525281293913cb24318818c2),(155,p 0x2d6b162108),(310,p 0x294a)] ?_
  decide +kernel

theorem step12711 : Forces 14 118 10 [1,5,0,0,0,0,8,2,0,0,9,4,3] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step6016 : Forces 14 118 9 [1,5,0,0,0,0,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12705⟩, step12706⟩, step12707⟩, step12708⟩, True.intro⟩, True.intro⟩, step12709⟩, step12710⟩, step12711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6017 : Forces 14 118 9 [1,5,0,0,0,0,0,2,8,0,0,4,3] [] Required := by
  refine priced 10002 [(254,p 0x1b6cd5246a905554d134618830c2),(311,p 0x1b6cd5246a905534d134518828c2),(85,p 0x1b6cd5246a9055344d34518828c2),(84,p 0x1b64a52452904d134b24418820c2),(142,p 0x1b54a52452904d134b24418820c2),(169,p 0x36529444f34924318818c2),(113,p 0x36529444d2c924318818c2),(170,p 0x36529444d2c91c318818c2)] ?_
  decide +kernel

end Pure14L118
