import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18630 : Forces 14 118 10 [1,4,0,0,0,0,3,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step18631 : Forces 14 118 10 [1,4,9,0,0,0,3,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step35112 : Forces 14 118 11 [1,4,0,9,0,0,3,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step35113 : Forces 14 118 11 [1,4,10,9,0,0,3,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step66910 : Forces 14 118 12 [1,4,0,9,10,0,3,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66911 : Forces 14 118 12 [1,4,11,9,10,0,3,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step66912 : Forces 14 118 12 [1,4,0,9,10,11,3,0,0,0,7,6,2] [] Required := by
  refine priced 40 [(2,p 0xdb29928389418420a2c418820c2),(2,p 0xdae9928389418420a2c418820c2),(2,p 0x6d74c941c420c24418820c2),(1,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step113513 : Forces 14 118 13 [1,4,0,9,10,0,3,11,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step113514 : Forces 14 118 13 [1,4,12,9,10,0,3,11,0,0,7,6,2] [] Required := by
  refine priced 10000 [(517,p 0x36d96940a49c99062873103186),(62,p 0x1b5ca4a04a4e4483143988),(445,p 0x1b5ca4a04a4e4473143188),(27,p 0x1b5c94a04a4e3c73143188),(10,p 0xca64a503c63143188),(99,p 0x5d325281e318a),(275,p 0x55325281e318a),(89,p 0x55325281a318a),(10,p 0x5494a4318c),(179,p 0x94a4318c)] ?_
  decide +kernel

theorem step113515 : Forces 14 118 13 [1,4,0,9,10,12,3,11,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step183313 : Forces 14 118 17 [1,4,0,9,10,0,3,11,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step185718 : Forces 14 118 18 [1,4,16,9,10,0,3,11,12,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step185719 : Forces 14 118 18 [1,4,16,9,10,17,3,11,12,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step185720 : Forces 14 118 18 [1,4,16,9,10,0,3,11,12,17,7,6,2] [] Required := by
  refine collision 0 4 9 12 30 ?_
  decide +kernel

theorem step183314 : Forces 14 118 17 [1,4,16,9,10,0,3,11,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step185718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183315 : Forces 14 118 17 [1,4,0,9,10,16,3,11,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step183316 : Forces 14 118 17 [1,4,0,9,10,0,3,11,12,16,7,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step177695 : Forces 14 118 16 [1,4,0,9,10,0,3,11,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step183313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183314⟩, True.intro⟩, True.intro⟩, step183315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168341 : Forces 14 118 15 [1,4,0,9,10,0,3,11,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177695
  decide +kernel

theorem step150680 : Forces 14 118 14 [1,4,0,9,10,0,3,11,12,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step168341
  decide +kernel

theorem step113516 : Forces 14 118 13 [1,4,0,9,10,0,3,11,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step150680
  decide +kernel

theorem step113517 : Forces 14 118 13 [1,4,0,9,10,0,3,11,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step66913 : Forces 14 118 12 [1,4,0,9,10,0,3,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step113513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113514⟩, True.intro⟩, True.intro⟩, step113515⟩, True.intro⟩, True.intro⟩, step113516⟩, step113517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113518 : Forces 14 118 13 [1,4,0,9,10,0,3,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113519 : Forces 14 118 13 [1,4,12,9,10,0,3,0,11,0,7,6,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113520 : Forces 14 118 13 [1,4,0,9,10,12,3,0,11,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113521 : Forces 14 118 13 [1,4,0,9,10,0,3,12,11,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113522 : Forces 14 118 13 [1,4,0,9,10,0,3,0,11,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step66914 : Forces 14 118 12 [1,4,0,9,10,0,3,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step113518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113519⟩, True.intro⟩, True.intro⟩, step113520⟩, True.intro⟩, step113521⟩, True.intro⟩, step113522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66915 : Forces 14 118 12 [1,4,0,9,10,0,3,0,0,11,7,6,2] [] Required := by
  refine priced 9998 [(882,p 0xdaa520e44831439882c518828c2),(294,p 0xba64a0e44731431882c418820c2),(589,p 0x1344841c398c)] ?_
  decide +kernel

theorem step35114 : Forces 14 118 11 [1,4,0,9,10,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step66910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66911⟩, True.intro⟩, True.intro⟩, step66912⟩, True.intro⟩, step66913⟩, step66914⟩, step66915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35115 : Forces 14 118 11 [1,4,0,9,0,10,3,0,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step35116 : Forces 14 118 11 [1,4,0,9,0,0,3,10,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step66916 : Forces 14 118 12 [1,4,0,9,0,0,3,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66917 : Forces 14 118 12 [1,4,11,9,0,0,3,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113523 : Forces 14 118 13 [1,4,0,9,11,0,3,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113524 : Forces 14 118 13 [1,4,12,9,11,0,3,0,10,0,7,6,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113525 : Forces 14 118 13 [1,4,0,9,11,12,3,0,10,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113526 : Forces 14 118 13 [1,4,0,9,11,0,3,12,10,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113527 : Forces 14 118 13 [1,4,0,9,11,0,3,0,10,12,7,6,2] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step66918 : Forces 14 118 12 [1,4,0,9,11,0,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step113523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113524⟩, True.intro⟩, True.intro⟩, step113525⟩, True.intro⟩, step113526⟩, True.intro⟩, step113527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66919 : Forces 14 118 12 [1,4,0,9,0,11,3,0,10,0,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step113528 : Forces 14 118 13 [1,4,0,9,0,0,3,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step113529 : Forces 14 118 13 [1,4,12,9,0,0,3,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step113530 : Forces 14 118 13 [1,4,0,9,12,0,3,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step113531 : Forces 14 118 13 [1,4,0,9,0,12,3,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113532 : Forces 14 118 13 [1,4,0,9,0,0,3,11,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step66920 : Forces 14 118 12 [1,4,0,9,0,0,3,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step113528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113529⟩, True.intro⟩, step113530⟩, step113531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66921 : Forces 14 118 12 [1,4,0,9,0,0,3,0,10,11,7,6,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step35117 : Forces 14 118 11 [1,4,0,9,0,0,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step66916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66917⟩, True.intro⟩, step66918⟩, step66919⟩, True.intro⟩, step66920⟩, True.intro⟩, step66921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35118 : Forces 14 118 11 [1,4,0,9,0,0,3,0,0,10,7,6,2] [] Required := by
  refine priced 10002 [(370,p 0x1b5ca41c9a241482c518828c2),(212,p 0x1b54a41c8a239482c518828c2),(265,p 0x1954941c89e394824418820c2),(52,p 0x174c941c89e394824418820c2),(477,p 0x154c941c89e294824418820c2)] ?_
  decide +kernel

theorem step18632 : Forces 14 118 10 [1,4,0,9,0,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35113⟩, True.intro⟩, step35114⟩, step35115⟩, True.intro⟩, step35116⟩, step35117⟩, step35118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35119 : Forces 14 118 11 [1,4,0,0,9,0,3,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step35120 : Forces 14 118 11 [1,4,10,0,9,0,3,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step66922 : Forces 14 118 12 [1,4,0,10,9,0,3,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66923 : Forces 14 118 12 [1,4,11,10,9,0,3,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step66924 : Forces 14 118 12 [1,4,0,10,9,11,3,0,0,0,7,6,2] [] Required := by
  refine priced 40 [(2,p 0xdb29928389418420a2c418820c2),(2,p 0xdae9928389418420a2c418820c2),(2,p 0x6d74c941c420c24418820c2),(1,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step113533 : Forces 14 118 13 [1,4,0,10,9,0,3,11,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step113534 : Forces 14 118 13 [1,4,12,10,9,0,3,11,0,0,7,6,2] [] Required := by
  refine priced 10001 [(714,p 0x1b6ca4a0524e4c83143988),(715,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step113535 : Forces 14 118 13 [1,4,0,10,9,12,3,11,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step183317 : Forces 14 118 17 [1,4,0,10,9,0,3,11,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step183318 : Forces 14 118 17 [1,4,16,10,9,0,3,11,12,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step183319 : Forces 14 118 17 [1,4,0,10,9,16,3,11,12,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step183320 : Forces 14 118 17 [1,4,0,10,9,0,3,11,12,16,7,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step177696 : Forces 14 118 16 [1,4,0,10,9,0,3,11,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step183317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183318⟩, True.intro⟩, True.intro⟩, step183319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168342 : Forces 14 118 15 [1,4,0,10,9,0,3,11,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177696
  decide +kernel

theorem step150681 : Forces 14 118 14 [1,4,0,10,9,0,3,11,12,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step168342
  decide +kernel

theorem step113536 : Forces 14 118 13 [1,4,0,10,9,0,3,11,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step150681
  decide +kernel

theorem step113537 : Forces 14 118 13 [1,4,0,10,9,0,3,11,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step66925 : Forces 14 118 12 [1,4,0,10,9,0,3,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step113533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113534⟩, True.intro⟩, True.intro⟩, step113535⟩, True.intro⟩, True.intro⟩, step113536⟩, step113537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113538 : Forces 14 118 13 [1,4,0,10,9,0,3,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113539 : Forces 14 118 13 [1,4,12,10,9,0,3,0,11,0,7,6,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113540 : Forces 14 118 13 [1,4,0,10,9,12,3,0,11,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113541 : Forces 14 118 13 [1,4,0,10,9,0,3,12,11,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113542 : Forces 14 118 13 [1,4,0,10,9,0,3,0,11,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step66926 : Forces 14 118 12 [1,4,0,10,9,0,3,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step113538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113539⟩, True.intro⟩, True.intro⟩, step113540⟩, True.intro⟩, step113541⟩, True.intro⟩, step113542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66927 : Forces 14 118 12 [1,4,0,10,9,0,3,0,0,11,7,6,2] [] Required := by
  refine priced 9998 [(882,p 0xdaa520e44831439882c518828c2),(294,p 0xba64a0e44731431882c418820c2),(589,p 0x1344841c398c)] ?_
  decide +kernel

theorem step35121 : Forces 14 118 11 [1,4,0,10,9,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step66922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66923⟩, True.intro⟩, True.intro⟩, step66924⟩, True.intro⟩, step66925⟩, step66926⟩, step66927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35122 : Forces 14 118 11 [1,4,0,0,9,10,3,0,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step35123 : Forces 14 118 11 [1,4,0,0,9,0,3,10,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step66928 : Forces 14 118 12 [1,4,0,0,9,0,3,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66929 : Forces 14 118 12 [1,4,11,0,9,0,3,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113543 : Forces 14 118 13 [1,4,0,11,9,0,3,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113544 : Forces 14 118 13 [1,4,12,11,9,0,3,0,10,0,7,6,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113545 : Forces 14 118 13 [1,4,0,11,9,12,3,0,10,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113546 : Forces 14 118 13 [1,4,0,11,9,0,3,12,10,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113547 : Forces 14 118 13 [1,4,0,11,9,0,3,0,10,12,7,6,2] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step66930 : Forces 14 118 12 [1,4,0,11,9,0,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step113543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113544⟩, True.intro⟩, True.intro⟩, step113545⟩, True.intro⟩, step113546⟩, True.intro⟩, step113547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113548 : Forces 14 118 13 [1,4,0,0,9,11,3,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step113549 : Forces 14 118 13 [1,4,12,0,9,11,3,0,10,0,7,6,2] [] Required := by
  refine priced 10002 [(714,p 0x64b524992838841858841842082102),(715,p 0x5ca524992838841858841842082102),(1428,p 0x2a529244841c2108),(1429,p 0xa5282108)] ?_
  decide +kernel

theorem step183321 : Forces 14 118 17 [1,4,0,12,9,11,3,0,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step183322 : Forces 14 118 17 [1,4,16,12,9,11,3,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step185721 : Forces 14 118 18 [1,4,0,12,9,11,3,16,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185722 : Forces 14 118 18 [1,4,17,12,9,11,3,16,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 29 ?_
  decide +kernel

theorem step185723 : Forces 14 118 18 [1,4,0,12,9,11,3,16,10,17,7,6,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step183323 : Forces 14 118 17 [1,4,0,12,9,11,3,16,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183324 : Forces 14 118 17 [1,4,0,12,9,11,3,0,10,16,7,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step177697 : Forces 14 118 16 [1,4,0,12,9,11,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step183321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183323⟩, True.intro⟩, step183324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168343 : Forces 14 118 15 [1,4,0,12,9,11,3,0,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177697
  decide +kernel

theorem step150682 : Forces 14 118 14 [1,4,0,12,9,11,3,0,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step168343
  decide +kernel

theorem step113550 : Forces 14 118 13 [1,4,0,12,9,11,3,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step150682
  decide +kernel

theorem step113551 : Forces 14 118 13 [1,4,0,0,9,11,3,12,10,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113552 : Forces 14 118 13 [1,4,0,0,9,11,3,0,10,12,7,6,2] [] Required := by
  refine priced 9999 [(1000,p 0x15250712830f24418820c2),(333,p 0x13250710830f24418820c2),(667,p 0x89083891c318818c2)] ?_
  decide +kernel

theorem step66931 : Forces 14 118 12 [1,4,0,0,9,11,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step113548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113549⟩, step113550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113551⟩, True.intro⟩, step113552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113553 : Forces 14 118 13 [1,4,0,0,9,0,3,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step113554 : Forces 14 118 13 [1,4,12,0,9,0,3,11,10,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4873182908)] ?_
  decide +kernel

theorem step113555 : Forces 14 118 13 [1,4,0,12,9,0,3,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step113556 : Forces 14 118 13 [1,4,0,0,9,12,3,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113557 : Forces 14 118 13 [1,4,0,0,9,0,3,11,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step66932 : Forces 14 118 12 [1,4,0,0,9,0,3,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step113553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113554⟩, step113555⟩, True.intro⟩, step113556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66933 : Forces 14 118 12 [1,4,0,0,9,0,3,0,10,11,7,6,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step35124 : Forces 14 118 11 [1,4,0,0,9,0,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step66928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66929⟩, step66930⟩, True.intro⟩, step66931⟩, True.intro⟩, step66932⟩, True.intro⟩, step66933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35125 : Forces 14 118 11 [1,4,0,0,9,0,3,0,0,10,7,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b54a41c890628f2c518828c2),(1,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step18633 : Forces 14 118 10 [1,4,0,0,9,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35120⟩, step35121⟩, True.intro⟩, step35122⟩, True.intro⟩, step35123⟩, step35124⟩, step35125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18634 : Forces 14 118 10 [1,4,0,0,0,9,3,0,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step18635 : Forces 14 118 10 [1,4,0,0,0,0,3,9,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step35126 : Forces 14 118 11 [1,4,0,0,0,0,3,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step35127 : Forces 14 118 11 [1,4,10,0,0,0,3,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step66934 : Forces 14 118 12 [1,4,0,10,0,0,3,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66935 : Forces 14 118 12 [1,4,11,10,0,0,3,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113558 : Forces 14 118 13 [1,4,0,10,11,0,3,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113559 : Forces 14 118 13 [1,4,12,10,11,0,3,0,9,0,7,6,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113560 : Forces 14 118 13 [1,4,0,10,11,12,3,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113561 : Forces 14 118 13 [1,4,0,10,11,0,3,12,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113562 : Forces 14 118 13 [1,4,0,10,11,0,3,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step66936 : Forces 14 118 12 [1,4,0,10,11,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step113558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113559⟩, True.intro⟩, True.intro⟩, step113560⟩, True.intro⟩, step113561⟩, True.intro⟩, step113562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113563 : Forces 14 118 13 [1,4,0,10,0,11,3,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113564 : Forces 14 118 13 [1,4,12,10,0,11,3,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(714,p 0x192d49264a0e21061e2948),(715,p 0x172949264a0e21061e2948),(1428,p 0x2a529244841c314a),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step113565 : Forces 14 118 13 [1,4,0,10,12,11,3,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step113566 : Forces 14 118 13 [1,4,0,10,0,11,3,12,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113567 : Forces 14 118 13 [1,4,0,10,0,11,3,0,9,12,7,6,2] [] Required := by
  refine priced 9999 [(1000,p 0x2a4a0e25061e394824418820c2),(333,p 0x264a0e21061e394824418820c2),(667,p 0x44841c394a1c318818c2)] ?_
  decide +kernel

theorem step66937 : Forces 14 118 12 [1,4,0,10,0,11,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step113563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113564⟩, True.intro⟩, step113565⟩, True.intro⟩, True.intro⟩, step113566⟩, True.intro⟩, step113567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113568 : Forces 14 118 13 [1,4,0,10,0,0,3,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step113569 : Forces 14 118 13 [1,4,12,10,0,0,3,11,9,0,7,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x5ca52479a2948),(1428,p 0x5ca5247962948),(1429,p 0x294a1e294a)] ?_
  decide +kernel

theorem step183325 : Forces 14 118 17 [1,4,0,10,12,0,3,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step183326 : Forces 14 118 17 [1,4,16,10,12,0,3,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185724 : Forces 14 118 18 [1,4,0,10,12,16,3,11,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185725 : Forces 14 118 18 [1,4,17,10,12,16,3,11,9,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step185726 : Forces 14 118 18 [1,4,0,10,12,16,3,11,9,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step183327 : Forces 14 118 17 [1,4,0,10,12,16,3,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183328 : Forces 14 118 17 [1,4,0,10,12,0,3,11,9,16,7,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step177698 : Forces 14 118 16 [1,4,0,10,12,0,3,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183326⟩, True.intro⟩, True.intro⟩, step183327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168344 : Forces 14 118 15 [1,4,0,10,12,0,3,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177698
  decide +kernel

theorem step150683 : Forces 14 118 14 [1,4,0,10,12,0,3,11,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step168344
  decide +kernel

theorem step113570 : Forces 14 118 13 [1,4,0,10,12,0,3,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step150683
  decide +kernel

theorem step113571 : Forces 14 118 13 [1,4,0,10,0,12,3,11,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113572 : Forces 14 118 13 [1,4,0,10,0,0,3,11,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step66938 : Forces 14 118 12 [1,4,0,10,0,0,3,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step113568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113569⟩, True.intro⟩, step113570⟩, step113571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66939 : Forces 14 118 12 [1,4,0,10,0,0,3,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step35128 : Forces 14 118 11 [1,4,0,10,0,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step66934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66935⟩, True.intro⟩, step66936⟩, step66937⟩, True.intro⟩, step66938⟩, True.intro⟩, step66939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66940 : Forces 14 118 12 [1,4,0,0,10,0,3,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66941 : Forces 14 118 12 [1,4,11,0,10,0,3,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113573 : Forces 14 118 13 [1,4,0,11,10,0,3,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113574 : Forces 14 118 13 [1,4,12,11,10,0,3,0,9,0,7,6,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113575 : Forces 14 118 13 [1,4,0,11,10,12,3,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113576 : Forces 14 118 13 [1,4,0,11,10,0,3,12,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113577 : Forces 14 118 13 [1,4,0,11,10,0,3,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step66942 : Forces 14 118 12 [1,4,0,11,10,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step113573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113574⟩, True.intro⟩, True.intro⟩, step113575⟩, True.intro⟩, step113576⟩, True.intro⟩, step113577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113578 : Forces 14 118 13 [1,4,0,0,10,11,3,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step113579 : Forces 14 118 13 [1,4,12,0,10,11,3,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(714,p 0x64b524992838841858841842082102),(715,p 0x5ca524992838841858841842082102),(1428,p 0x2a529244841c2108),(1429,p 0xa5282108)] ?_
  decide +kernel

theorem step183329 : Forces 14 118 17 [1,4,0,12,10,11,3,0,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step183330 : Forces 14 118 17 [1,4,16,12,10,11,3,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step185727 : Forces 14 118 18 [1,4,0,12,10,11,3,16,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185728 : Forces 14 118 18 [1,4,17,12,10,11,3,16,9,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step185729 : Forces 14 118 18 [1,4,0,12,10,11,3,16,9,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step183331 : Forces 14 118 17 [1,4,0,12,10,11,3,16,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183332 : Forces 14 118 17 [1,4,0,12,10,11,3,0,9,16,7,6,2] [] Required := by
  refine priced 13 [(1,p 0xa928389418420a2c418820c2),(1,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step177699 : Forces 14 118 16 [1,4,0,12,10,11,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183331⟩, True.intro⟩, step183332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168345 : Forces 14 118 15 [1,4,0,12,10,11,3,0,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177699
  decide +kernel

theorem step150684 : Forces 14 118 14 [1,4,0,12,10,11,3,0,9,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step168345
  decide +kernel

theorem step113580 : Forces 14 118 13 [1,4,0,12,10,11,3,0,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step150684
  decide +kernel

theorem step113581 : Forces 14 118 13 [1,4,0,0,10,11,3,12,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113582 : Forces 14 118 13 [1,4,0,0,10,11,3,0,9,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step66943 : Forces 14 118 12 [1,4,0,0,10,11,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step113578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113579⟩, step113580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113581⟩, True.intro⟩, step113582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113583 : Forces 14 118 13 [1,4,0,0,10,0,3,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step113584 : Forces 14 118 13 [1,4,12,0,10,0,3,11,9,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4873182908)] ?_
  decide +kernel

theorem step183333 : Forces 14 118 17 [1,4,0,12,10,0,3,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step183334 : Forces 14 118 17 [1,4,16,12,10,0,3,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185730 : Forces 14 118 18 [1,4,0,12,10,16,3,11,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185731 : Forces 14 118 18 [1,4,17,12,10,16,3,11,9,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step185732 : Forces 14 118 18 [1,4,0,12,10,16,3,11,9,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step183335 : Forces 14 118 17 [1,4,0,12,10,16,3,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183336 : Forces 14 118 17 [1,4,0,12,10,0,3,11,9,16,7,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step177700 : Forces 14 118 16 [1,4,0,12,10,0,3,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183334⟩, True.intro⟩, True.intro⟩, step183335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168346 : Forces 14 118 15 [1,4,0,12,10,0,3,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177700
  decide +kernel

theorem step150685 : Forces 14 118 14 [1,4,0,12,10,0,3,11,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step168346
  decide +kernel

theorem step113585 : Forces 14 118 13 [1,4,0,12,10,0,3,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step150685
  decide +kernel

theorem step113586 : Forces 14 118 13 [1,4,0,0,10,12,3,11,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113587 : Forces 14 118 13 [1,4,0,0,10,0,3,11,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step66944 : Forces 14 118 12 [1,4,0,0,10,0,3,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step113583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113584⟩, step113585⟩, True.intro⟩, step113586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66945 : Forces 14 118 12 [1,4,0,0,10,0,3,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step35129 : Forces 14 118 11 [1,4,0,0,10,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step66940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66941⟩, step66942⟩, True.intro⟩, step66943⟩, True.intro⟩, step66944⟩, True.intro⟩, step66945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35130 : Forces 14 118 11 [1,4,0,0,0,10,3,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step35131 : Forces 14 118 11 [1,4,0,0,0,0,3,10,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step35132 : Forces 14 118 11 [1,4,0,0,0,0,3,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step18636 : Forces 14 118 10 [1,4,0,0,0,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35127⟩, step35128⟩, step35129⟩, step35130⟩, True.intro⟩, step35131⟩, True.intro⟩, step35132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18637 : Forces 14 118 10 [1,4,0,0,0,0,3,0,0,9,7,6,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step9463 : Forces 14 118 9 [1,4,0,0,0,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18631⟩, step18632⟩, step18633⟩, step18634⟩, True.intro⟩, step18635⟩, step18636⟩, step18637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3971 : Forces 14 118 8 [1,4,0,0,0,0,3,0,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step9463
  decide +kernel

end Pure14L118
