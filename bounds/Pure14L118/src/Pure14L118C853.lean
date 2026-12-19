import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39121 : Forces 14 118 11 [1,6,0,0,8,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step74550 : Forces 14 118 12 [1,6,10,0,8,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step74551 : Forces 14 118 12 [1,6,10,11,8,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(189,p 0x6db6ca4a0524e4c83143988),(377,p 0x6db64a4a0524e4c83143988),(189,p 0x6db64a4a0524e4c73143988),(94,p 0x36daa4a50252722398a),(283,p 0x36caa4a50252722398a),(283,p 0x36caa4a5025271e398a),(94,p 0x36baa4a5025271e398a)] ?_
  decide +kernel

theorem step74552 : Forces 14 118 12 [1,6,10,0,8,11,4,9,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step122018 : Forces 14 118 13 [1,6,10,0,8,0,4,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122019 : Forces 14 118 13 [1,6,10,12,8,0,4,9,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step122020 : Forces 14 118 13 [1,6,10,0,8,12,4,9,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step170873 : Forces 14 118 15 [1,6,10,0,8,0,4,9,11,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step170874 : Forces 14 118 15 [1,6,10,14,8,0,4,9,11,12,0,3,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step179370 : Forces 14 118 16 [1,6,10,0,8,14,4,9,11,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179371 : Forces 14 118 16 [1,6,10,15,8,14,4,9,11,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step179372 : Forces 14 118 16 [1,6,10,0,8,14,4,9,11,12,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170875 : Forces 14 118 15 [1,6,10,0,8,14,4,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step179370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170876 : Forces 14 118 15 [1,6,10,0,8,0,4,9,11,12,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155068 : Forces 14 118 14 [1,6,10,0,8,0,4,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step170873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170874⟩, True.intro⟩, step170875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122021 : Forces 14 118 13 [1,6,10,0,8,0,4,9,11,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155068
  decide +kernel

theorem step122022 : Forces 14 118 13 [1,6,10,0,8,0,4,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74553 : Forces 14 118 12 [1,6,10,0,8,0,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step122018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122019⟩, True.intro⟩, step122020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122021⟩, step122022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122023 : Forces 14 118 13 [1,6,10,0,8,0,4,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122024 : Forces 14 118 13 [1,6,10,12,8,0,4,9,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step122025 : Forces 14 118 13 [1,6,10,0,8,12,4,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step170877 : Forces 14 118 15 [1,6,10,0,8,0,4,9,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step170878 : Forces 14 118 15 [1,6,10,14,8,0,4,9,12,11,0,3,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step179373 : Forces 14 118 16 [1,6,10,0,8,14,4,9,12,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179374 : Forces 14 118 16 [1,6,10,15,8,14,4,9,12,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step179375 : Forces 14 118 16 [1,6,10,0,8,14,4,9,12,11,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step170879 : Forces 14 118 15 [1,6,10,0,8,14,4,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step179373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170880 : Forces 14 118 15 [1,6,10,0,8,0,4,9,12,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155069 : Forces 14 118 14 [1,6,10,0,8,0,4,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step170877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170878⟩, True.intro⟩, step170879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122026 : Forces 14 118 13 [1,6,10,0,8,0,4,9,12,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155069
  decide +kernel

theorem step122027 : Forces 14 118 13 [1,6,10,0,8,0,4,9,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74554 : Forces 14 118 12 [1,6,10,0,8,0,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step122023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122024⟩, True.intro⟩, step122025⟩, True.intro⟩, True.intro⟩, step122026⟩, True.intro⟩, step122027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74555 : Forces 14 118 12 [1,6,10,0,8,0,4,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39122 : Forces 14 118 11 [1,6,10,0,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74551⟩, True.intro⟩, step74552⟩, True.intro⟩, True.intro⟩, step74553⟩, step74554⟩, step74555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74556 : Forces 14 118 12 [1,6,0,10,8,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step74557 : Forces 14 118 12 [1,6,11,10,8,0,4,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step74558 : Forces 14 118 12 [1,6,0,10,8,11,4,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6d94940a49c4a4c2c518828c2),(357,p 0x6d95494a04a4e24418820c2),(358,p 0x6d95494a04a4e24318818c2)] ?_
  decide +kernel

theorem step122028 : Forces 14 118 13 [1,6,0,10,8,0,4,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step122029 : Forces 14 118 13 [1,6,12,10,8,0,4,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122030 : Forces 14 118 13 [1,6,0,10,8,12,4,9,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122031 : Forces 14 118 13 [1,6,0,10,8,0,4,9,11,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step170881 : Forces 14 118 15 [1,6,0,10,8,0,4,9,11,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step170882 : Forces 14 118 15 [1,6,14,10,8,0,4,9,11,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step170883 : Forces 14 118 15 [1,6,0,10,8,14,4,9,11,0,12,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step170884 : Forces 14 118 15 [1,6,0,10,8,0,4,9,11,14,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step155070 : Forces 14 118 14 [1,6,0,10,8,0,4,9,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step170881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170882⟩, True.intro⟩, True.intro⟩, step170883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122032 : Forces 14 118 13 [1,6,0,10,8,0,4,9,11,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step155070
  decide +kernel

theorem step74559 : Forces 14 118 12 [1,6,0,10,8,0,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step122028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122029⟩, True.intro⟩, True.intro⟩, step122030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122031⟩, step122032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122033 : Forces 14 118 13 [1,6,0,10,8,0,4,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step122034 : Forces 14 118 13 [1,6,12,10,8,0,4,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122035 : Forces 14 118 13 [1,6,0,10,8,12,4,9,0,11,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x6cd5a8d94940a49c4a4c2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c2c418820c2),(769,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122036 : Forces 14 118 13 [1,6,0,10,8,0,4,9,12,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step170885 : Forces 14 118 15 [1,6,0,10,8,0,4,9,0,11,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170886 : Forces 14 118 15 [1,6,14,10,8,0,4,9,0,11,12,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6ca4a0524e4c83143988),(715,p 0x2a4a50252722398a)] ?_
  decide +kernel

theorem step170887 : Forces 14 118 15 [1,6,0,10,8,14,4,9,0,11,12,3,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step170888 : Forces 14 118 15 [1,6,0,10,8,0,4,9,14,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step155071 : Forces 14 118 14 [1,6,0,10,8,0,4,9,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step170885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170886⟩, True.intro⟩, True.intro⟩, step170887⟩, True.intro⟩, True.intro⟩, step170888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122037 : Forces 14 118 13 [1,6,0,10,8,0,4,9,0,11,12,3,2] [] Required := by
  refine advance 6 8 ?_ step155071
  decide +kernel

theorem step74560 : Forces 14 118 12 [1,6,0,10,8,0,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step122033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122034⟩, True.intro⟩, True.intro⟩, step122035⟩, True.intro⟩, True.intro⟩, step122036⟩, True.intro⟩, step122037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122038 : Forces 14 118 13 [1,6,0,10,8,0,4,9,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step122039 : Forces 14 118 13 [1,6,12,10,8,0,4,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122040 : Forces 14 118 13 [1,6,0,10,8,12,4,9,0,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step179376 : Forces 14 118 16 [1,6,0,10,8,0,4,9,12,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179377 : Forces 14 118 16 [1,6,15,10,8,0,4,9,12,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step179378 : Forces 14 118 16 [1,6,0,10,8,15,4,9,12,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step186084 : Forces 14 118 18 [1,6,0,10,8,0,4,9,12,15,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step186085 : Forces 14 118 18 [1,6,17,10,8,0,4,9,12,15,11,3,2] [] Required := by
  refine collision 1 5 8 12 41 ?_
  decide +kernel

theorem step186086 : Forces 14 118 18 [1,6,0,10,8,17,4,9,12,15,11,3,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step184183 : Forces 14 118 17 [1,6,0,10,8,0,4,9,12,15,11,3,2] [] Required := by
  refine splitGap ?_ step186084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186085⟩, True.intro⟩, True.intro⟩, step186086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179379 : Forces 14 118 16 [1,6,0,10,8,0,4,9,12,15,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184183
  decide +kernel

theorem step170889 : Forces 14 118 15 [1,6,0,10,8,0,4,9,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step179376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179377⟩, True.intro⟩, True.intro⟩, step179378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155072 : Forces 14 118 14 [1,6,0,10,8,0,4,9,12,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170889
  decide +kernel

theorem step122041 : Forces 14 118 13 [1,6,0,10,8,0,4,9,12,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155072
  decide +kernel

theorem step179380 : Forces 14 118 16 [1,6,0,10,8,0,4,9,0,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179381 : Forces 14 118 16 [1,6,15,10,8,0,4,9,0,12,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a50252722398a),(1,p 0x4a52)] ?_
  decide +kernel

theorem step179382 : Forces 14 118 16 [1,6,0,10,8,15,4,9,0,12,11,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step179383 : Forces 14 118 16 [1,6,0,10,8,0,4,9,15,12,11,3,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step170890 : Forces 14 118 15 [1,6,0,10,8,0,4,9,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step179380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179381⟩, True.intro⟩, True.intro⟩, step179382⟩, True.intro⟩, True.intro⟩, step179383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155073 : Forces 14 118 14 [1,6,0,10,8,0,4,9,0,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170890
  decide +kernel

theorem step122042 : Forces 14 118 13 [1,6,0,10,8,0,4,9,0,12,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155073
  decide +kernel

theorem step74561 : Forces 14 118 12 [1,6,0,10,8,0,4,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step122038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122039⟩, True.intro⟩, True.intro⟩, step122040⟩, True.intro⟩, True.intro⟩, step122041⟩, step122042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39123 : Forces 14 118 11 [1,6,0,10,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74557⟩, True.intro⟩, True.intro⟩, step74558⟩, True.intro⟩, True.intro⟩, step74559⟩, step74560⟩, step74561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39124 : Forces 14 118 11 [1,6,0,0,8,10,4,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x36daa5250292712930f2c418820c2),(370,p 0x1b6d5252812938b1c318818c2),(371,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step74562 : Forces 14 118 12 [1,6,0,0,8,0,4,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step122043 : Forces 14 118 13 [1,6,11,0,8,0,4,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122044 : Forces 14 118 13 [1,6,11,12,8,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step122045 : Forces 14 118 13 [1,6,11,0,8,12,4,9,10,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step170891 : Forces 14 118 15 [1,6,11,0,8,0,4,9,10,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step170892 : Forces 14 118 15 [1,6,11,14,8,0,4,9,10,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step170893 : Forces 14 118 15 [1,6,11,0,8,14,4,9,10,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step170894 : Forces 14 118 15 [1,6,11,0,8,0,4,9,10,12,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step155074 : Forces 14 118 14 [1,6,11,0,8,0,4,9,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step170891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170892⟩, True.intro⟩, step170893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122046 : Forces 14 118 13 [1,6,11,0,8,0,4,9,10,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155074
  decide +kernel

theorem step122047 : Forces 14 118 13 [1,6,11,0,8,0,4,9,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74563 : Forces 14 118 12 [1,6,11,0,8,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step122043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122044⟩, True.intro⟩, step122045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122046⟩, step122047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74564 : Forces 14 118 12 [1,6,0,11,8,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step74565 : Forces 14 118 12 [1,6,0,0,8,11,4,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step122048 : Forces 14 118 13 [1,6,0,0,8,0,4,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step122049 : Forces 14 118 13 [1,6,12,0,8,0,4,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step122050 : Forces 14 118 13 [1,6,0,12,8,0,4,9,10,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step122051 : Forces 14 118 13 [1,6,0,0,8,12,4,9,10,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step122052 : Forces 14 118 13 [1,6,0,0,8,0,4,9,10,11,12,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step74566 : Forces 14 118 12 [1,6,0,0,8,0,4,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step122048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122049⟩, step122050⟩, True.intro⟩, step122051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122053 : Forces 14 118 13 [1,6,0,0,8,0,4,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step122054 : Forces 14 118 13 [1,6,12,0,8,0,4,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step179384 : Forces 14 118 16 [1,6,0,12,8,0,4,9,10,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step186087 : Forces 14 118 18 [1,6,15,12,8,0,4,9,10,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step186088 : Forces 14 118 18 [1,6,15,12,8,17,4,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step186089 : Forces 14 118 18 [1,6,15,12,8,0,4,9,10,17,11,3,2] [] Required := by
  refine collision 1 4 9 13 33 ?_
  decide +kernel

theorem step184184 : Forces 14 118 17 [1,6,15,12,8,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step186087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179385 : Forces 14 118 16 [1,6,15,12,8,0,4,9,10,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184184
  decide +kernel

theorem step179386 : Forces 14 118 16 [1,6,0,12,8,15,4,9,10,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179387 : Forces 14 118 16 [1,6,0,12,8,0,4,9,10,15,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step170895 : Forces 14 118 15 [1,6,0,12,8,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step179384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179385⟩, True.intro⟩, True.intro⟩, step179386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155075 : Forces 14 118 14 [1,6,0,12,8,0,4,9,10,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170895
  decide +kernel

theorem step122055 : Forces 14 118 13 [1,6,0,12,8,0,4,9,10,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155075
  decide +kernel

theorem step122056 : Forces 14 118 13 [1,6,0,0,8,12,4,9,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122057 : Forces 14 118 13 [1,6,0,0,8,0,4,9,10,12,11,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step74567 : Forces 14 118 12 [1,6,0,0,8,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step122053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122054⟩, step122055⟩, True.intro⟩, step122056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39125 : Forces 14 118 11 [1,6,0,0,8,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74563⟩, step74564⟩, True.intro⟩, step74565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74566⟩, step74567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74568 : Forces 14 118 12 [1,6,0,0,8,0,4,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122058 : Forces 14 118 13 [1,6,11,0,8,0,4,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122059 : Forces 14 118 13 [1,6,11,12,8,0,4,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step170896 : Forces 14 118 15 [1,6,11,0,8,12,4,9,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170897 : Forces 14 118 15 [1,6,11,14,8,12,4,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step170898 : Forces 14 118 15 [1,6,11,0,8,12,4,9,14,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step170899 : Forces 14 118 15 [1,6,11,0,8,12,4,9,0,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155076 : Forces 14 118 14 [1,6,11,0,8,12,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step170896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170898⟩, True.intro⟩, step170899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122060 : Forces 14 118 13 [1,6,11,0,8,12,4,9,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155076
  decide +kernel

theorem step170900 : Forces 14 118 15 [1,6,11,0,8,0,4,9,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step170901 : Forces 14 118 15 [1,6,11,14,8,0,4,9,12,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step170902 : Forces 14 118 15 [1,6,11,0,8,14,4,9,12,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step170903 : Forces 14 118 15 [1,6,11,0,8,0,4,9,12,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155077 : Forces 14 118 14 [1,6,11,0,8,0,4,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step170900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170901⟩, True.intro⟩, step170902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122061 : Forces 14 118 13 [1,6,11,0,8,0,4,9,12,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155077
  decide +kernel

theorem step122062 : Forces 14 118 13 [1,6,11,0,8,0,4,9,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74569 : Forces 14 118 12 [1,6,11,0,8,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step122058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122059⟩, True.intro⟩, step122060⟩, True.intro⟩, True.intro⟩, step122061⟩, True.intro⟩, step122062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122063 : Forces 14 118 13 [1,6,0,11,8,0,4,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step122064 : Forces 14 118 13 [1,6,12,11,8,0,4,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step122065 : Forces 14 118 13 [1,6,0,11,8,12,4,9,0,10,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x6cd5a8d94940a49c4a4c2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c2c418820c2),(769,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122066 : Forces 14 118 13 [1,6,0,11,8,0,4,9,12,10,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step170904 : Forces 14 118 15 [1,6,0,11,8,0,4,9,0,10,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170905 : Forces 14 118 15 [1,6,14,11,8,0,4,9,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step170906 : Forces 14 118 15 [1,6,0,11,8,14,4,9,0,10,12,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step170907 : Forces 14 118 15 [1,6,0,11,8,0,4,9,14,10,12,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step155078 : Forces 14 118 14 [1,6,0,11,8,0,4,9,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step170904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170905⟩, True.intro⟩, True.intro⟩, step170906⟩, True.intro⟩, True.intro⟩, step170907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122067 : Forces 14 118 13 [1,6,0,11,8,0,4,9,0,10,12,3,2] [] Required := by
  refine advance 6 8 ?_ step155078
  decide +kernel

theorem step74570 : Forces 14 118 12 [1,6,0,11,8,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step122063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122064⟩, True.intro⟩, True.intro⟩, step122065⟩, True.intro⟩, True.intro⟩, step122066⟩, True.intro⟩, step122067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122068 : Forces 14 118 13 [1,6,0,0,8,11,4,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step122069 : Forces 14 118 13 [1,6,12,0,8,11,4,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step122070 : Forces 14 118 13 [1,6,0,12,8,11,4,9,0,10,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x6cd5a8d94940a49c4a4c2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c2c418820c2),(769,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122071 : Forces 14 118 13 [1,6,0,0,8,11,4,9,12,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step122072 : Forces 14 118 13 [1,6,0,0,8,11,4,9,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74571 : Forces 14 118 12 [1,6,0,0,8,11,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step122068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122069⟩, step122070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122071⟩, True.intro⟩, step122072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122073 : Forces 14 118 13 [1,6,0,0,8,0,4,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step170908 : Forces 14 118 15 [1,6,12,0,8,0,4,9,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step170909 : Forces 14 118 15 [1,6,12,14,8,0,4,9,11,10,0,3,2] [] Required := by
  refine collision 2 5 6 10 34 ?_
  decide +kernel

theorem step170910 : Forces 14 118 15 [1,6,12,0,8,14,4,9,11,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step170911 : Forces 14 118 15 [1,6,12,0,8,0,4,9,11,10,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155079 : Forces 14 118 14 [1,6,12,0,8,0,4,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step170908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170909⟩, True.intro⟩, step170910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122074 : Forces 14 118 13 [1,6,12,0,8,0,4,9,11,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155079
  decide +kernel

theorem step122075 : Forces 14 118 13 [1,6,0,12,8,0,4,9,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step122076 : Forces 14 118 13 [1,6,0,0,8,12,4,9,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122077 : Forces 14 118 13 [1,6,0,0,8,0,4,9,11,10,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step74572 : Forces 14 118 12 [1,6,0,0,8,0,4,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step122073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122074⟩, step122075⟩, True.intro⟩, step122076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122078 : Forces 14 118 13 [1,6,0,0,8,0,4,9,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122079 : Forces 14 118 13 [1,6,12,0,8,0,4,9,0,10,11,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x5ca4a04a4e44731458a41842082102),(1428,p 0x1294873182108)] ?_
  decide +kernel

theorem step179388 : Forces 14 118 16 [1,6,0,12,8,0,4,9,0,10,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179389 : Forces 14 118 16 [1,6,15,12,8,0,4,9,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step179390 : Forces 14 118 16 [1,6,0,12,8,15,4,9,0,10,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a04a4e24318818c2)] ?_
  decide +kernel

theorem step179391 : Forces 14 118 16 [1,6,0,12,8,0,4,9,15,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step170912 : Forces 14 118 15 [1,6,0,12,8,0,4,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step179388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179389⟩, True.intro⟩, True.intro⟩, step179390⟩, True.intro⟩, True.intro⟩, step179391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155080 : Forces 14 118 14 [1,6,0,12,8,0,4,9,0,10,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170912
  decide +kernel

theorem step122080 : Forces 14 118 13 [1,6,0,12,8,0,4,9,0,10,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155080
  decide +kernel

theorem step122081 : Forces 14 118 13 [1,6,0,0,8,12,4,9,0,10,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122082 : Forces 14 118 13 [1,6,0,0,8,0,4,9,12,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step74573 : Forces 14 118 12 [1,6,0,0,8,0,4,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step122078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122079⟩, step122080⟩, True.intro⟩, step122081⟩, True.intro⟩, True.intro⟩, step122082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39126 : Forces 14 118 11 [1,6,0,0,8,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74569⟩, step74570⟩, True.intro⟩, step74571⟩, True.intro⟩, True.intro⟩, step74572⟩, True.intro⟩, step74573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39127 : Forces 14 118 11 [1,6,0,0,8,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21040 : Forces 14 118 10 [1,6,0,0,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39122⟩, step39123⟩, True.intro⟩, step39124⟩, True.intro⟩, True.intro⟩, step39125⟩, step39126⟩, step39127⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
