import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31688 : Forces 13 101 9 [1,3,0,5,6,0,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step31689 : Forces 13 101 9 [1,3,8,5,6,0,0,0,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31690 : Forces 13 101 9 [1,3,0,5,6,8,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(455,p 0x64c5a8cb2a92730839441c834618830c2),(454,p 0x64c5a8caa990730739439c834518828c2),(1818,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step67098 : Forces 13 101 10 [1,3,0,5,6,0,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67099 : Forces 13 101 10 [1,3,9,5,6,0,8,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step122751 : Forces 13 101 11 [1,3,0,5,6,9,8,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step122752 : Forces 13 101 11 [1,3,10,5,6,9,8,0,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step122753 : Forces 13 101 11 [1,3,0,5,6,9,8,10,0,7,0,2] [] Required := by
  refine priced 10000 [(270,p 0x64c5a8c98940949c4a4c34518828c2),(541,p 0x64c5a8c98940949c4a4c2c518828c2),(270,p 0x3262d464a4a04a4e2c518828c2),(1892,p 0x5ad6)] ?_
  decide +kernel

theorem step122754 : Forces 13 101 11 [1,3,0,5,6,9,8,0,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step122755 : Forces 13 101 11 [1,3,0,5,6,9,8,0,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step67100 : Forces 13 101 10 [1,3,0,5,6,9,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step122751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122753⟩, step122754⟩, True.intro⟩, step122755⟩, True.intro⟩
  decide +kernel

theorem step67101 : Forces 13 101 10 [1,3,0,5,6,0,8,9,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step122756 : Forces 13 101 11 [1,3,0,5,6,0,8,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122757 : Forces 13 101 11 [1,3,10,5,6,0,8,0,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step122758 : Forces 13 101 11 [1,3,0,5,6,10,8,0,9,7,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step122759 : Forces 13 101 11 [1,3,0,5,6,0,8,10,9,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step366681 : Forces 13 101 14 [1,3,0,5,6,0,8,0,9,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366682 : Forces 13 101 14 [1,3,13,5,6,0,8,0,9,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366683 : Forces 13 101 14 [1,3,0,5,6,13,8,0,9,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366684 : Forces 13 101 14 [1,3,0,5,6,0,8,13,9,7,10,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step285560 : Forces 13 101 13 [1,3,0,5,6,0,8,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step366681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366682⟩, True.intro⟩, True.intro⟩, step366683⟩, True.intro⟩, step366684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196367 : Forces 13 101 12 [1,3,0,5,6,0,8,0,9,7,10,2] [] Required := by
  refine advance 10 12 ?_ step285560
  decide +kernel

theorem step122760 : Forces 13 101 11 [1,3,0,5,6,0,8,0,9,7,10,2] [] Required := by
  refine advance 3 5 ?_ step196367
  decide +kernel

theorem step67102 : Forces 13 101 10 [1,3,0,5,6,0,8,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step122756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122757⟩, True.intro⟩, True.intro⟩, step122758⟩, True.intro⟩, step122759⟩, True.intro⟩, True.intro⟩, step122760⟩, True.intro⟩
  decide +kernel

theorem step67103 : Forces 13 101 10 [1,3,0,5,6,0,8,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31691 : Forces 13 101 9 [1,3,0,5,6,0,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step67098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67099⟩, True.intro⟩, True.intro⟩, step67100⟩, True.intro⟩, step67101⟩, step67102⟩, True.intro⟩, step67103⟩, True.intro⟩
  decide +kernel

theorem step67104 : Forces 13 101 10 [1,3,0,5,6,0,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67105 : Forces 13 101 10 [1,3,9,5,6,0,0,8,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step67106 : Forces 13 101 10 [1,3,0,5,6,9,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step67107 : Forces 13 101 10 [1,3,0,5,6,0,9,8,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step67108 : Forces 13 101 10 [1,3,0,5,6,0,0,8,9,7,0,2] [] Required := by
  refine priced 10000 [(278,p 0x3262d4316918b4154c831439882c518828c2),(555,p 0x3262d4316918b4134c831439882c518828c2),(278,p 0x3262d4316918b41344731439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step67109 : Forces 13 101 10 [1,3,0,5,6,0,0,8,0,7,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31692 : Forces 13 101 9 [1,3,0,5,6,0,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step67104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67105⟩, True.intro⟩, True.intro⟩, step67106⟩, step67107⟩, True.intro⟩, step67108⟩, True.intro⟩, step67109⟩, True.intro⟩
  decide +kernel

theorem step67110 : Forces 13 101 10 [1,3,0,5,6,0,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67111 : Forces 13 101 10 [1,3,9,5,6,0,0,0,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step67112 : Forces 13 101 10 [1,3,0,5,6,9,0,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step122761 : Forces 13 101 11 [1,3,0,5,6,0,9,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122762 : Forces 13 101 11 [1,3,10,5,6,0,9,0,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step122763 : Forces 13 101 11 [1,3,0,5,6,10,9,0,8,7,0,2] [] Required := by
  refine priced 10003 [(625,p 0x19316a18b4992907128308414420834518828c2),(417,p 0x64c5a862d254941c420c2c518828c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step122764 : Forces 13 101 11 [1,3,0,5,6,0,9,10,8,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step122765 : Forces 13 101 11 [1,3,0,5,6,0,9,0,8,7,10,2] [] Required := by
  refine priced 10000 [(889,p 0x32520e44831439882c518828c2),(222,p 0x2a4a0e3c731439882c518828c2),(1556,p 0x318c)] ?_
  decide +kernel

theorem step67113 : Forces 13 101 10 [1,3,0,5,6,0,9,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step122761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122762⟩, True.intro⟩, True.intro⟩, step122763⟩, True.intro⟩, step122764⟩, True.intro⟩, True.intro⟩, step122765⟩, True.intro⟩
  decide +kernel

theorem step67114 : Forces 13 101 10 [1,3,0,5,6,0,0,9,8,7,0,2] [] Required := by
  refine priced 10000 [(278,p 0x3262d4316918b4154c831439882c518828c2),(555,p 0x3262d4316918b4134c831439882c518828c2),(278,p 0x3262d4316918b41344731439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step67115 : Forces 13 101 10 [1,3,0,5,6,0,0,0,8,7,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31693 : Forces 13 101 9 [1,3,0,5,6,0,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step67110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67111⟩, True.intro⟩, True.intro⟩, step67112⟩, step67113⟩, step67114⟩, True.intro⟩, True.intro⟩, step67115⟩, True.intro⟩
  decide +kernel

theorem step67116 : Forces 13 101 10 [1,3,0,5,6,0,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step67117 : Forces 13 101 10 [1,3,9,5,6,0,0,0,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step67118 : Forces 13 101 10 [1,3,0,5,6,9,0,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step285561 : Forces 13 101 13 [1,3,0,5,6,0,9,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285562 : Forces 13 101 13 [1,3,12,5,6,0,9,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step366685 : Forces 13 101 14 [1,3,0,5,6,12,9,0,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step366686 : Forces 13 101 14 [1,3,13,5,6,12,9,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step412960 : Forces 13 101 15 [1,3,0,5,6,12,9,13,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412961 : Forces 13 101 15 [1,3,14,5,6,12,9,13,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step412962 : Forces 13 101 15 [1,3,0,5,6,12,9,13,14,7,8,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step366687 : Forces 13 101 14 [1,3,0,5,6,12,9,13,0,7,8,2] [] Required := by
  refine splitGap ?_ step412960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366688 : Forces 13 101 14 [1,3,0,5,6,12,9,0,13,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x54941c420c2c518828c2)] ?_
  decide +kernel

theorem step285563 : Forces 13 101 13 [1,3,0,5,6,12,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step366685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366687⟩, step366688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366689 : Forces 13 101 14 [1,3,0,5,6,0,9,12,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366690 : Forces 13 101 14 [1,3,13,5,6,0,9,12,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step412963 : Forces 13 101 15 [1,3,0,5,6,13,9,12,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412964 : Forces 13 101 15 [1,3,14,5,6,13,9,12,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step412965 : Forces 13 101 15 [1,3,0,5,6,13,9,12,14,7,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step366691 : Forces 13 101 14 [1,3,0,5,6,13,9,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step412963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412966 : Forces 13 101 15 [1,3,0,5,6,0,9,12,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step412967 : Forces 13 101 15 [1,3,14,5,6,0,9,12,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step412968 : Forces 13 101 15 [1,3,0,5,6,14,9,12,13,7,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step366692 : Forces 13 101 14 [1,3,0,5,6,0,9,12,13,7,8,2] [] Required := by
  refine splitGap ?_ step412966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412967⟩, True.intro⟩, True.intro⟩, step412968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285564 : Forces 13 101 13 [1,3,0,5,6,0,9,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step366689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366690⟩, True.intro⟩, True.intro⟩, step366691⟩, True.intro⟩, True.intro⟩, step366692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366693 : Forces 13 101 14 [1,3,0,5,6,0,9,0,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366694 : Forces 13 101 14 [1,3,13,5,6,0,9,0,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step366695 : Forces 13 101 14 [1,3,0,5,6,13,9,0,12,7,8,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step412969 : Forces 13 101 15 [1,3,0,5,6,0,9,13,12,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step412970 : Forces 13 101 15 [1,3,14,5,6,0,9,13,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step412971 : Forces 13 101 15 [1,3,0,5,6,14,9,13,12,7,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step366696 : Forces 13 101 14 [1,3,0,5,6,0,9,13,12,7,8,2] [] Required := by
  refine splitGap ?_ step412969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412970⟩, True.intro⟩, True.intro⟩, step412971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285565 : Forces 13 101 13 [1,3,0,5,6,0,9,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step366693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366694⟩, True.intro⟩, True.intro⟩, step366695⟩, True.intro⟩, step366696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196368 : Forces 13 101 12 [1,3,0,5,6,0,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step285561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285562⟩, True.intro⟩, True.intro⟩, step285563⟩, True.intro⟩, step285564⟩, step285565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122766 : Forces 13 101 11 [1,3,0,5,6,0,9,0,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step196368
  decide +kernel

theorem step67119 : Forces 13 101 10 [1,3,0,5,6,0,9,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step122766
  decide +kernel

theorem step285566 : Forces 13 101 13 [1,3,0,5,6,0,0,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step285567 : Forces 13 101 13 [1,3,12,5,6,0,0,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step366697 : Forces 13 101 14 [1,3,0,5,6,12,0,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step366698 : Forces 13 101 14 [1,3,13,5,6,12,0,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step412972 : Forces 13 101 15 [1,3,0,5,6,12,13,9,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412973 : Forces 13 101 15 [1,3,14,5,6,12,13,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step412974 : Forces 13 101 15 [1,3,0,5,6,12,13,9,14,7,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step366699 : Forces 13 101 14 [1,3,0,5,6,12,13,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step412972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412975 : Forces 13 101 15 [1,3,0,5,6,12,0,9,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step412976 : Forces 13 101 15 [1,3,14,5,6,12,0,9,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step412977 : Forces 13 101 15 [1,3,0,5,6,12,14,9,13,7,8,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step366700 : Forces 13 101 14 [1,3,0,5,6,12,0,9,13,7,8,2] [] Required := by
  refine splitGap ?_ step412975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285568 : Forces 13 101 13 [1,3,0,5,6,12,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step366697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366699⟩, True.intro⟩, step366700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366701 : Forces 13 101 14 [1,3,0,5,6,0,12,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366702 : Forces 13 101 14 [1,3,13,5,6,0,12,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step412978 : Forces 13 101 15 [1,3,0,5,6,13,12,9,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412979 : Forces 13 101 15 [1,3,14,5,6,13,12,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step412980 : Forces 13 101 15 [1,3,0,5,6,13,12,9,14,7,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step366703 : Forces 13 101 14 [1,3,0,5,6,13,12,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step412978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412981 : Forces 13 101 15 [1,3,0,5,6,0,12,9,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step412982 : Forces 13 101 15 [1,3,14,5,6,0,12,9,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step412983 : Forces 13 101 15 [1,3,0,5,6,14,12,9,13,7,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step366704 : Forces 13 101 14 [1,3,0,5,6,0,12,9,13,7,8,2] [] Required := by
  refine splitGap ?_ step412981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412982⟩, True.intro⟩, True.intro⟩, step412983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285569 : Forces 13 101 13 [1,3,0,5,6,0,12,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step366701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366702⟩, True.intro⟩, True.intro⟩, step366703⟩, True.intro⟩, True.intro⟩, step366704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285570 : Forces 13 101 13 [1,3,0,5,6,0,0,9,12,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step196369 : Forces 13 101 12 [1,3,0,5,6,0,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step285566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285567⟩, True.intro⟩, True.intro⟩, step285568⟩, step285569⟩, True.intro⟩, step285570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122767 : Forces 13 101 11 [1,3,0,5,6,0,0,9,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step196369
  decide +kernel

theorem step67120 : Forces 13 101 10 [1,3,0,5,6,0,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step122767
  decide +kernel

theorem step67121 : Forces 13 101 10 [1,3,0,5,6,0,0,0,9,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31694 : Forces 13 101 9 [1,3,0,5,6,0,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step67116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67117⟩, True.intro⟩, True.intro⟩, step67118⟩, step67119⟩, step67120⟩, step67121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14337 : Forces 13 101 8 [1,3,0,5,6,0,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step31688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31689⟩, True.intro⟩, True.intro⟩, step31690⟩, step31691⟩, step31692⟩, step31693⟩, True.intro⟩, step31694⟩, True.intro⟩
  decide +kernel

end Pure13L101
