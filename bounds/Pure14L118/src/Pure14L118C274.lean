import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28970 : Forces 14 118 11 [1,3,0,0,0,0,5,9,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step28971 : Forces 14 118 11 [1,3,10,0,0,0,5,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step53535 : Forces 14 118 12 [1,3,0,10,0,0,5,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53536 : Forces 14 118 12 [1,3,11,10,0,0,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step93055 : Forces 14 118 13 [1,3,0,10,11,0,5,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93056 : Forces 14 118 13 [1,3,12,10,11,0,5,9,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step93057 : Forces 14 118 13 [1,3,0,10,11,12,5,9,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93058 : Forces 14 118 13 [1,3,0,10,11,0,5,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step136171 : Forces 14 118 14 [1,3,0,10,11,0,5,9,0,7,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136172 : Forces 14 118 14 [1,3,13,10,11,0,5,9,0,7,12,6,2] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step136173 : Forces 14 118 14 [1,3,0,10,11,13,5,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step136174 : Forces 14 118 14 [1,3,0,10,11,0,5,9,13,7,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step93059 : Forces 14 118 13 [1,3,0,10,11,0,5,9,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step136171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136172⟩, True.intro⟩, True.intro⟩, step136173⟩, True.intro⟩, True.intro⟩, step136174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53537 : Forces 14 118 12 [1,3,0,10,11,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93056⟩, True.intro⟩, True.intro⟩, step93057⟩, True.intro⟩, True.intro⟩, step93058⟩, True.intro⟩, step93059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93060 : Forces 14 118 13 [1,3,0,10,0,11,5,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step93061 : Forces 14 118 13 [1,3,12,10,0,11,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step93062 : Forces 14 118 13 [1,3,0,10,12,11,5,9,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93063 : Forces 14 118 13 [1,3,0,10,0,11,5,9,12,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step93064 : Forces 14 118 13 [1,3,0,10,0,11,5,9,0,7,12,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step53538 : Forces 14 118 12 [1,3,0,10,0,11,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93061⟩, True.intro⟩, step93062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93063⟩, True.intro⟩, step93064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53539 : Forces 14 118 12 [1,3,0,10,0,0,5,9,11,7,0,6,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step53540 : Forces 14 118 12 [1,3,0,10,0,0,5,9,0,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step28972 : Forces 14 118 11 [1,3,0,10,0,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53536⟩, True.intro⟩, step53537⟩, step53538⟩, True.intro⟩, True.intro⟩, step53539⟩, True.intro⟩, step53540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53541 : Forces 14 118 12 [1,3,0,0,10,0,5,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53542 : Forces 14 118 12 [1,3,11,0,10,0,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step93065 : Forces 14 118 13 [1,3,0,11,10,0,5,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93066 : Forces 14 118 13 [1,3,12,11,10,0,5,9,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step93067 : Forces 14 118 13 [1,3,0,11,10,12,5,9,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93068 : Forces 14 118 13 [1,3,0,11,10,0,5,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step136175 : Forces 14 118 14 [1,3,0,11,10,0,5,9,0,7,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136176 : Forces 14 118 14 [1,3,13,11,10,0,5,9,0,7,12,6,2] [] Required := by
  refine collision 1 4 9 13 27 ?_
  decide +kernel

theorem step136177 : Forces 14 118 14 [1,3,0,11,10,13,5,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step136178 : Forces 14 118 14 [1,3,0,11,10,0,5,9,13,7,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step93069 : Forces 14 118 13 [1,3,0,11,10,0,5,9,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step136175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136176⟩, True.intro⟩, True.intro⟩, step136177⟩, True.intro⟩, True.intro⟩, step136178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53543 : Forces 14 118 12 [1,3,0,11,10,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93066⟩, True.intro⟩, True.intro⟩, step93067⟩, True.intro⟩, True.intro⟩, step93068⟩, True.intro⟩, step93069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93070 : Forces 14 118 13 [1,3,0,0,10,11,5,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93071 : Forces 14 118 13 [1,3,12,0,10,11,5,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step93072 : Forces 14 118 13 [1,3,0,12,10,11,5,9,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93073 : Forces 14 118 13 [1,3,0,0,10,11,5,9,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step93074 : Forces 14 118 13 [1,3,0,0,10,11,5,9,0,7,12,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step53544 : Forces 14 118 12 [1,3,0,0,10,11,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93071⟩, step93072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93073⟩, True.intro⟩, step93074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53545 : Forces 14 118 12 [1,3,0,0,10,0,5,9,11,7,0,6,2] [] Required := by
  refine priced 10000 [(385,p 0x1b356a1ab48b5a0a92628f2c518828c2),(128,p 0x1b356a1ab48b5a0990628f2c518828c2),(256,p 0xd9ab50b5a4990628d2c518828c2),(513,p 0x6cd5a888e628b24418820c2)] ?_
  decide +kernel

theorem step93075 : Forces 14 118 13 [1,3,0,0,10,0,5,9,0,7,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93076 : Forces 14 118 13 [1,3,12,0,10,0,5,9,0,7,11,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x5ca4a04a4e44731458841842082102),(667,p 0x2a4a5044731458841842082102)] ?_
  decide +kernel

theorem step136179 : Forces 14 118 14 [1,3,0,12,10,0,5,9,0,7,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136180 : Forces 14 118 14 [1,3,13,12,10,0,5,9,0,7,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136181 : Forces 14 118 14 [1,3,0,12,10,13,5,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step136182 : Forces 14 118 14 [1,3,0,12,10,0,5,9,13,7,11,6,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step93077 : Forces 14 118 13 [1,3,0,12,10,0,5,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step136179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136180⟩, True.intro⟩, True.intro⟩, step136181⟩, True.intro⟩, True.intro⟩, step136182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93078 : Forces 14 118 13 [1,3,0,0,10,12,5,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step93079 : Forces 14 118 13 [1,3,0,0,10,0,5,9,12,7,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step53546 : Forces 14 118 12 [1,3,0,0,10,0,5,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step93075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93076⟩, step93077⟩, True.intro⟩, step93078⟩, True.intro⟩, True.intro⟩, step93079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28973 : Forces 14 118 11 [1,3,0,0,10,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53542⟩, step53543⟩, True.intro⟩, step53544⟩, True.intro⟩, True.intro⟩, step53545⟩, True.intro⟩, step53546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53547 : Forces 14 118 12 [1,3,0,0,0,10,5,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step53548 : Forces 14 118 12 [1,3,11,0,0,10,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step53549 : Forces 14 118 12 [1,3,0,11,0,10,5,9,0,7,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93080 : Forces 14 118 13 [1,3,0,0,11,10,5,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93081 : Forces 14 118 13 [1,3,12,0,11,10,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step93082 : Forces 14 118 13 [1,3,0,12,11,10,5,9,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93083 : Forces 14 118 13 [1,3,0,0,11,10,5,9,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step93084 : Forces 14 118 13 [1,3,0,0,11,10,5,9,0,7,12,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step53550 : Forces 14 118 12 [1,3,0,0,11,10,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step93080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93081⟩, step93082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93083⟩, True.intro⟩, step93084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53551 : Forces 14 118 12 [1,3,0,0,0,10,5,9,11,7,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step53552 : Forces 14 118 12 [1,3,0,0,0,10,5,9,0,7,11,6,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step28974 : Forces 14 118 11 [1,3,0,0,0,10,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53548⟩, step53549⟩, step53550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53551⟩, True.intro⟩, step53552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28975 : Forces 14 118 11 [1,3,0,0,0,0,5,9,10,7,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step28976 : Forces 14 118 11 [1,3,0,0,0,0,5,9,0,7,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1729281293913cb24418820c2),(1,p 0x1525281293913cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step15399 : Forces 14 118 10 [1,3,0,0,0,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28971⟩, step28972⟩, step28973⟩, step28974⟩, True.intro⟩, True.intro⟩, step28975⟩, True.intro⟩, step28976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28977 : Forces 14 118 11 [1,3,0,0,0,0,5,0,9,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step53553 : Forces 14 118 12 [1,3,10,0,0,0,5,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step53554 : Forces 14 118 12 [1,3,10,11,0,0,5,0,9,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4cf18a40a51852882942),(1,p 0x21081e294a)] ?_
  decide +kernel

theorem step93085 : Forces 14 118 13 [1,3,10,0,11,0,5,0,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step93086 : Forces 14 118 13 [1,3,10,12,11,0,5,0,9,7,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5a86ad254a41c99062873103186),(588,p 0x366ad431692a520e4473143188),(589,p 0x8420318c)] ?_
  decide +kernel

theorem step93087 : Forces 14 118 13 [1,3,10,0,11,12,5,0,9,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step93088 : Forces 14 118 13 [1,3,10,0,11,0,5,12,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step93089 : Forces 14 118 13 [1,3,10,0,11,0,5,0,9,7,12,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step53555 : Forces 14 118 12 [1,3,10,0,11,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step93085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93086⟩, True.intro⟩, step93087⟩, True.intro⟩, step93088⟩, True.intro⟩, True.intro⟩, step93089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53556 : Forces 14 118 12 [1,3,10,0,0,11,5,0,9,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step53557 : Forces 14 118 12 [1,3,10,0,0,0,5,11,9,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step53558 : Forces 14 118 12 [1,3,10,0,0,0,5,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a278c41852082902),(2,p 0x54941c89e68841842082102),(2,p 0x4c841c79a2108)] ?_
  decide +kernel

theorem step28978 : Forces 14 118 11 [1,3,10,0,0,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step53553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53554⟩, step53555⟩, step53556⟩, True.intro⟩, step53557⟩, True.intro⟩, True.intro⟩, step53558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28979 : Forces 14 118 11 [1,3,0,10,0,0,5,0,9,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step53559 : Forces 14 118 12 [1,3,0,0,10,0,5,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step93090 : Forces 14 118 13 [1,3,11,0,10,0,5,0,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step93091 : Forces 14 118 13 [1,3,11,12,10,0,5,0,9,7,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5a86ad254a41c99062873103186),(588,p 0x366ad431692a520e4473143188),(589,p 0x8420318c)] ?_
  decide +kernel

theorem step136183 : Forces 14 118 14 [1,3,11,0,10,12,5,0,9,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step136184 : Forces 14 118 14 [1,3,11,13,10,12,5,0,9,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step136185 : Forces 14 118 14 [1,3,11,0,10,12,5,13,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step136186 : Forces 14 118 14 [1,3,11,0,10,12,5,0,9,7,13,6,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step93092 : Forces 14 118 13 [1,3,11,0,10,12,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step136183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136185⟩, True.intro⟩, True.intro⟩, step136186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93093 : Forces 14 118 13 [1,3,11,0,10,0,5,12,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step93094 : Forces 14 118 13 [1,3,11,0,10,0,5,0,9,7,12,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step53560 : Forces 14 118 12 [1,3,11,0,10,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step93090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93091⟩, True.intro⟩, step93092⟩, True.intro⟩, step93093⟩, True.intro⟩, True.intro⟩, step93094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53561 : Forces 14 118 12 [1,3,0,11,10,0,5,0,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step53562 : Forces 14 118 12 [1,3,0,0,10,11,5,0,9,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step53563 : Forces 14 118 12 [1,3,0,0,10,0,5,11,9,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step53564 : Forces 14 118 12 [1,3,0,0,10,0,5,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28980 : Forces 14 118 11 [1,3,0,0,10,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step53559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53560⟩, step53561⟩, True.intro⟩, step53562⟩, True.intro⟩, step53563⟩, True.intro⟩, True.intro⟩, step53564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53565 : Forces 14 118 12 [1,3,0,0,0,10,5,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step53566 : Forces 14 118 12 [1,3,11,0,0,10,5,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step53567 : Forces 14 118 12 [1,3,0,11,0,10,5,0,9,7,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad435692a520e29062239482c518828c2),(577,p 0x366ad435692a520e25061e39482c518828c2),(192,p 0x366ad42d692a520e25061e314824418820c2)] ?_
  decide +kernel

theorem step93095 : Forces 14 118 13 [1,3,0,0,11,10,5,0,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step93096 : Forces 14 118 13 [1,3,12,0,11,10,5,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step93097 : Forces 14 118 13 [1,3,0,12,11,10,5,0,9,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step93098 : Forces 14 118 13 [1,3,0,0,11,10,5,12,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step93099 : Forces 14 118 13 [1,3,0,0,11,10,5,0,9,7,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x15250710830d24418820c2)] ?_
  decide +kernel

theorem step53568 : Forces 14 118 12 [1,3,0,0,11,10,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step93095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93096⟩, step93097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93098⟩, True.intro⟩, True.intro⟩, step93099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53569 : Forces 14 118 12 [1,3,0,0,0,10,5,11,9,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step53570 : Forces 14 118 12 [1,3,0,0,0,10,5,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step28981 : Forces 14 118 11 [1,3,0,0,0,10,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step53565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53566⟩, step53567⟩, step53568⟩, True.intro⟩, True.intro⟩, step53569⟩, True.intro⟩, True.intro⟩, step53570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28982 : Forces 14 118 11 [1,3,0,0,0,0,5,10,9,7,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step28983 : Forces 14 118 11 [1,3,0,0,0,0,5,0,9,7,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step15400 : Forces 14 118 10 [1,3,0,0,0,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step28977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28978⟩, step28979⟩, step28980⟩, step28981⟩, True.intro⟩, step28982⟩, True.intro⟩, True.intro⟩, step28983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15401 : Forces 14 118 10 [1,3,0,0,0,0,5,0,0,7,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step15402 : Forces 14 118 10 [1,3,0,0,0,0,5,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step15403 : Forces 14 118 10 [1,3,9,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step28984 : Forces 14 118 11 [1,3,0,9,0,0,5,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28985 : Forces 14 118 11 [1,3,10,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step53571 : Forces 14 118 12 [1,3,0,9,10,0,5,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step53572 : Forces 14 118 12 [1,3,11,9,10,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step53573 : Forces 14 118 12 [1,3,0,9,10,11,5,0,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d74c941c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step93100 : Forces 14 118 13 [1,3,0,9,10,0,5,11,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93101 : Forces 14 118 13 [1,3,12,9,10,0,5,11,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93102 : Forces 14 118 13 [1,3,0,9,10,12,5,11,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step162588 : Forces 14 118 15 [1,3,0,9,10,0,5,11,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162589 : Forces 14 118 15 [1,3,14,9,10,0,5,11,12,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step162590 : Forces 14 118 15 [1,3,0,9,10,14,5,11,12,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step162591 : Forces 14 118 15 [1,3,0,9,10,0,5,11,12,14,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136187 : Forces 14 118 14 [1,3,0,9,10,0,5,11,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step162588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162589⟩, True.intro⟩, True.intro⟩, step162590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93103 : Forces 14 118 13 [1,3,0,9,10,0,5,11,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136187
  decide +kernel

theorem step93104 : Forces 14 118 13 [1,3,0,9,10,0,5,11,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step53574 : Forces 14 118 12 [1,3,0,9,10,0,5,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step93100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93101⟩, True.intro⟩, True.intro⟩, step93102⟩, True.intro⟩, True.intro⟩, step93103⟩, step93104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93105 : Forces 14 118 13 [1,3,0,9,10,0,5,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step93106 : Forces 14 118 13 [1,3,12,9,10,0,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162592 : Forces 14 118 15 [1,3,0,9,10,12,5,0,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162593 : Forces 14 118 15 [1,3,14,9,10,12,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162594 : Forces 14 118 15 [1,3,0,9,10,12,5,14,11,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step162595 : Forces 14 118 15 [1,3,0,9,10,12,5,0,11,14,7,6,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step136188 : Forces 14 118 14 [1,3,0,9,10,12,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step162592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162594⟩, True.intro⟩, step162595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93107 : Forces 14 118 13 [1,3,0,9,10,12,5,0,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136188
  decide +kernel

theorem step162596 : Forces 14 118 15 [1,3,0,9,10,0,5,12,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162597 : Forces 14 118 15 [1,3,14,9,10,0,5,12,11,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step162598 : Forces 14 118 15 [1,3,0,9,10,14,5,12,11,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step162599 : Forces 14 118 15 [1,3,0,9,10,0,5,12,11,14,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136189 : Forces 14 118 14 [1,3,0,9,10,0,5,12,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step162596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162597⟩, True.intro⟩, True.intro⟩, step162598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93108 : Forces 14 118 13 [1,3,0,9,10,0,5,12,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136189
  decide +kernel

theorem step93109 : Forces 14 118 13 [1,3,0,9,10,0,5,0,11,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step53575 : Forces 14 118 12 [1,3,0,9,10,0,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step93105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93106⟩, True.intro⟩, True.intro⟩, step93107⟩, True.intro⟩, step93108⟩, True.intro⟩, step93109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53576 : Forces 14 118 12 [1,3,0,9,10,0,5,0,0,11,7,6,2] [] Required := by
  refine priced 16 [(1,p 0xdae520e44831439882c518828c2),(1,p 0xba64a0e447314318824418820c2),(1,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step28986 : Forces 14 118 11 [1,3,0,9,10,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step53571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53572⟩, True.intro⟩, True.intro⟩, step53573⟩, True.intro⟩, step53574⟩, step53575⟩, step53576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28987 : Forces 14 118 11 [1,3,0,9,0,10,5,0,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step28988 : Forces 14 118 11 [1,3,0,9,0,0,5,10,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step53577 : Forces 14 118 12 [1,3,0,9,0,0,5,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step53578 : Forces 14 118 12 [1,3,11,9,0,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93110 : Forces 14 118 13 [1,3,0,9,11,0,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step93111 : Forces 14 118 13 [1,3,12,9,11,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162600 : Forces 14 118 15 [1,3,0,9,11,12,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162601 : Forces 14 118 15 [1,3,14,9,11,12,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step181209 : Forces 14 118 17 [1,3,0,9,11,12,5,14,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181210 : Forces 14 118 17 [1,3,16,9,11,12,5,14,10,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step181211 : Forces 14 118 17 [1,3,0,9,11,12,5,14,10,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174488 : Forces 14 118 16 [1,3,0,9,11,12,5,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step181209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162602 : Forces 14 118 15 [1,3,0,9,11,12,5,14,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174488
  decide +kernel

theorem step162603 : Forces 14 118 15 [1,3,0,9,11,12,5,0,10,14,7,6,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step136190 : Forces 14 118 14 [1,3,0,9,11,12,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162602⟩, True.intro⟩, step162603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93112 : Forces 14 118 13 [1,3,0,9,11,12,5,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136190
  decide +kernel

theorem step162604 : Forces 14 118 15 [1,3,0,9,11,0,5,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162605 : Forces 14 118 15 [1,3,14,9,11,0,5,12,10,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step181212 : Forces 14 118 17 [1,3,0,9,11,14,5,12,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181213 : Forces 14 118 17 [1,3,16,9,11,14,5,12,10,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step181214 : Forces 14 118 17 [1,3,0,9,11,14,5,12,10,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174489 : Forces 14 118 16 [1,3,0,9,11,14,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step181212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162606 : Forces 14 118 15 [1,3,0,9,11,14,5,12,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174489
  decide +kernel

theorem step162607 : Forces 14 118 15 [1,3,0,9,11,0,5,12,10,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step136191 : Forces 14 118 14 [1,3,0,9,11,0,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162605⟩, True.intro⟩, True.intro⟩, step162606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93113 : Forces 14 118 13 [1,3,0,9,11,0,5,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136191
  decide +kernel

theorem step93114 : Forces 14 118 13 [1,3,0,9,11,0,5,0,10,12,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step53579 : Forces 14 118 12 [1,3,0,9,11,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93111⟩, True.intro⟩, True.intro⟩, step93112⟩, True.intro⟩, step93113⟩, True.intro⟩, step93114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93115 : Forces 14 118 13 [1,3,0,9,0,11,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step93116 : Forces 14 118 13 [1,3,12,9,0,11,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162608 : Forces 14 118 15 [1,3,0,9,12,11,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162609 : Forces 14 118 15 [1,3,14,9,12,11,5,0,10,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step185111 : Forces 14 118 18 [1,3,0,9,12,11,5,14,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185112 : Forces 14 118 18 [1,3,17,9,12,11,5,14,10,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step185113 : Forces 14 118 18 [1,3,0,9,12,11,5,14,10,17,7,6,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181215 : Forces 14 118 17 [1,3,0,9,12,11,5,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174490 : Forces 14 118 16 [1,3,0,9,12,11,5,14,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181215
  decide +kernel

theorem step162610 : Forces 14 118 15 [1,3,0,9,12,11,5,14,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174490
  decide +kernel

theorem step162611 : Forces 14 118 15 [1,3,0,9,12,11,5,0,10,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step136192 : Forces 14 118 14 [1,3,0,9,12,11,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162610⟩, True.intro⟩, step162611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93117 : Forces 14 118 13 [1,3,0,9,12,11,5,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136192
  decide +kernel

theorem step162612 : Forces 14 118 15 [1,3,0,9,0,11,5,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162613 : Forces 14 118 15 [1,3,14,9,0,11,5,12,10,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step186473 : Forces 14 118 19 [1,3,0,9,14,11,5,12,10,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186474 : Forces 14 118 19 [1,3,18,9,14,11,5,12,10,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step186475 : Forces 14 118 19 [1,3,0,9,14,11,5,12,10,18,7,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step185114 : Forces 14 118 18 [1,3,0,9,14,11,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step186473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181216 : Forces 14 118 17 [1,3,0,9,14,11,5,12,10,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step185114
  decide +kernel

theorem step174491 : Forces 14 118 16 [1,3,0,9,14,11,5,12,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181216
  decide +kernel

theorem step162614 : Forces 14 118 15 [1,3,0,9,14,11,5,12,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174491
  decide +kernel

theorem step162615 : Forces 14 118 15 [1,3,0,9,0,11,5,12,10,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step136193 : Forces 14 118 14 [1,3,0,9,0,11,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162613⟩, True.intro⟩, step162614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93118 : Forces 14 118 13 [1,3,0,9,0,11,5,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136193
  decide +kernel

theorem step93119 : Forces 14 118 13 [1,3,0,9,0,11,5,0,10,12,7,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53580 : Forces 14 118 12 [1,3,0,9,0,11,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93116⟩, True.intro⟩, step93117⟩, True.intro⟩, True.intro⟩, step93118⟩, True.intro⟩, step93119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93120 : Forces 14 118 13 [1,3,0,9,0,0,5,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93121 : Forces 14 118 13 [1,3,12,9,0,0,5,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93122 : Forces 14 118 13 [1,3,0,9,12,0,5,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step162616 : Forces 14 118 15 [1,3,0,9,0,12,5,11,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162617 : Forces 14 118 15 [1,3,14,9,0,12,5,11,10,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step162618 : Forces 14 118 15 [1,3,0,9,14,12,5,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step162619 : Forces 14 118 15 [1,3,0,9,0,12,5,11,10,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step136194 : Forces 14 118 14 [1,3,0,9,0,12,5,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162617⟩, True.intro⟩, step162618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93123 : Forces 14 118 13 [1,3,0,9,0,12,5,11,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136194
  decide +kernel

theorem step93124 : Forces 14 118 13 [1,3,0,9,0,0,5,11,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step53581 : Forces 14 118 12 [1,3,0,9,0,0,5,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93121⟩, True.intro⟩, step93122⟩, step93123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53582 : Forces 14 118 12 [1,3,0,9,0,0,5,0,10,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step28989 : Forces 14 118 11 [1,3,0,9,0,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step53577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53578⟩, True.intro⟩, step53579⟩, step53580⟩, True.intro⟩, step53581⟩, True.intro⟩, step53582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28990 : Forces 14 118 11 [1,3,0,9,0,0,5,0,0,10,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step15404 : Forces 14 118 10 [1,3,0,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step28984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28985⟩, True.intro⟩, step28986⟩, step28987⟩, True.intro⟩, step28988⟩, step28989⟩, step28990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
