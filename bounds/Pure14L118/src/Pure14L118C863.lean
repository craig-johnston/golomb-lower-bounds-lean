import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39296 : Forces 14 118 11 [1,6,0,0,0,0,4,9,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step39297 : Forces 14 118 11 [1,6,10,0,0,0,4,9,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step75066 : Forces 14 118 12 [1,6,0,10,0,0,4,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step75067 : Forces 14 118 12 [1,6,11,10,0,0,4,9,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step122595 : Forces 14 118 13 [1,6,0,10,11,0,4,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step122596 : Forces 14 118 13 [1,6,12,10,11,0,4,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122597 : Forces 14 118 13 [1,6,0,10,11,12,4,9,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122598 : Forces 14 118 13 [1,6,0,10,11,0,4,9,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step171140 : Forces 14 118 15 [1,6,0,10,11,0,4,9,0,8,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171141 : Forces 14 118 15 [1,6,14,10,11,0,4,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step171142 : Forces 14 118 15 [1,6,0,10,11,14,4,9,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 13 25 ?_
  decide +kernel

theorem step171143 : Forces 14 118 15 [1,6,0,10,11,0,4,9,14,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step155474 : Forces 14 118 14 [1,6,0,10,11,0,4,9,0,8,12,3,2] [] Required := by
  refine splitGap ?_ step171140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171141⟩, True.intro⟩, True.intro⟩, step171142⟩, True.intro⟩, True.intro⟩, step171143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122599 : Forces 14 118 13 [1,6,0,10,11,0,4,9,0,8,12,3,2] [] Required := by
  refine advance 6 8 ?_ step155474
  decide +kernel

theorem step75068 : Forces 14 118 12 [1,6,0,10,11,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122596⟩, True.intro⟩, True.intro⟩, step122597⟩, True.intro⟩, True.intro⟩, step122598⟩, True.intro⟩, step122599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75069 : Forces 14 118 12 [1,6,0,10,0,11,4,9,0,8,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step75070 : Forces 14 118 12 [1,6,0,10,0,0,4,9,11,8,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step75071 : Forces 14 118 12 [1,6,0,10,0,0,4,9,0,8,11,3,2] [] Required := by
  refine priced 10 [(1,p 0xb94940949c89e294824418820c2),(1,p 0xa92940949c89e294824318818c2)] ?_
  decide +kernel

theorem step39298 : Forces 14 118 11 [1,6,0,10,0,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75067⟩, True.intro⟩, step75068⟩, step75069⟩, True.intro⟩, True.intro⟩, step75070⟩, True.intro⟩, step75071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75072 : Forces 14 118 12 [1,6,0,0,10,0,4,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122600 : Forces 14 118 13 [1,6,11,0,10,0,4,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122601 : Forces 14 118 13 [1,6,11,12,10,0,4,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step171144 : Forces 14 118 15 [1,6,11,0,10,12,4,9,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171145 : Forces 14 118 15 [1,6,11,14,10,12,4,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step171146 : Forces 14 118 15 [1,6,11,0,10,12,4,9,14,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step171147 : Forces 14 118 15 [1,6,11,0,10,12,4,9,0,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155475 : Forces 14 118 14 [1,6,11,0,10,12,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step171144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171146⟩, True.intro⟩, step171147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122602 : Forces 14 118 13 [1,6,11,0,10,12,4,9,0,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155475
  decide +kernel

theorem step171148 : Forces 14 118 15 [1,6,11,0,10,0,4,9,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171149 : Forces 14 118 15 [1,6,11,14,10,0,4,9,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step171150 : Forces 14 118 15 [1,6,11,0,10,14,4,9,12,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step171151 : Forces 14 118 15 [1,6,11,0,10,0,4,9,12,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155476 : Forces 14 118 14 [1,6,11,0,10,0,4,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step171148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171149⟩, True.intro⟩, step171150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122603 : Forces 14 118 13 [1,6,11,0,10,0,4,9,12,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155476
  decide +kernel

theorem step122604 : Forces 14 118 13 [1,6,11,0,10,0,4,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75073 : Forces 14 118 12 [1,6,11,0,10,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122601⟩, True.intro⟩, step122602⟩, True.intro⟩, True.intro⟩, step122603⟩, True.intro⟩, step122604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122605 : Forces 14 118 13 [1,6,0,11,10,0,4,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step122606 : Forces 14 118 13 [1,6,12,11,10,0,4,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122607 : Forces 14 118 13 [1,6,0,11,10,12,4,9,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122608 : Forces 14 118 13 [1,6,0,11,10,0,4,9,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step171152 : Forces 14 118 15 [1,6,0,11,10,0,4,9,0,8,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171153 : Forces 14 118 15 [1,6,14,11,10,0,4,9,0,8,12,3,2] [] Required := by
  refine collision 2 4 9 13 25 ?_
  decide +kernel

theorem step171154 : Forces 14 118 15 [1,6,0,11,10,14,4,9,0,8,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a04a4e24318818c2)] ?_
  decide +kernel

theorem step171155 : Forces 14 118 15 [1,6,0,11,10,0,4,9,14,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step155477 : Forces 14 118 14 [1,6,0,11,10,0,4,9,0,8,12,3,2] [] Required := by
  refine splitGap ?_ step171152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171153⟩, True.intro⟩, True.intro⟩, step171154⟩, True.intro⟩, True.intro⟩, step171155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122609 : Forces 14 118 13 [1,6,0,11,10,0,4,9,0,8,12,3,2] [] Required := by
  refine advance 6 8 ?_ step155477
  decide +kernel

theorem step75074 : Forces 14 118 12 [1,6,0,11,10,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122606⟩, True.intro⟩, True.intro⟩, step122607⟩, True.intro⟩, True.intro⟩, step122608⟩, True.intro⟩, step122609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122610 : Forces 14 118 13 [1,6,0,0,10,11,4,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step171156 : Forces 14 118 15 [1,6,12,0,10,11,4,9,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171157 : Forces 14 118 15 [1,6,12,14,10,11,4,9,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step171158 : Forces 14 118 15 [1,6,12,0,10,11,4,9,14,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a868a41842082102),(834,p 0x6cd5a858841842082102)] ?_
  decide +kernel

theorem step171159 : Forces 14 118 15 [1,6,12,0,10,11,4,9,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155478 : Forces 14 118 14 [1,6,12,0,10,11,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step171156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171158⟩, True.intro⟩, step171159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122611 : Forces 14 118 13 [1,6,12,0,10,11,4,9,0,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step155478
  decide +kernel

theorem step122612 : Forces 14 118 13 [1,6,0,12,10,11,4,9,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122613 : Forces 14 118 13 [1,6,0,0,10,11,4,9,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step122614 : Forces 14 118 13 [1,6,0,0,10,11,4,9,0,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step75075 : Forces 14 118 12 [1,6,0,0,10,11,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122611⟩, step122612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122613⟩, True.intro⟩, step122614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122615 : Forces 14 118 13 [1,6,0,0,10,0,4,9,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step122616 : Forces 14 118 13 [1,6,12,0,10,0,4,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122617 : Forces 14 118 13 [1,6,0,12,10,0,4,9,11,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step122618 : Forces 14 118 13 [1,6,0,0,10,12,4,9,11,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step122619 : Forces 14 118 13 [1,6,0,0,10,0,4,9,11,8,12,3,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step75076 : Forces 14 118 12 [1,6,0,0,10,0,4,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122616⟩, step122617⟩, True.intro⟩, step122618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75077 : Forces 14 118 12 [1,6,0,0,10,0,4,9,0,8,11,3,2] [] Required := by
  refine priced 5 [(1,p 0xa92940949c88e628b24318818c2),(1,p 0x25291218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step39299 : Forces 14 118 11 [1,6,0,0,10,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75073⟩, step75074⟩, True.intro⟩, step75075⟩, True.intro⟩, True.intro⟩, step75076⟩, True.intro⟩, step75077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39300 : Forces 14 118 11 [1,6,0,0,0,10,4,9,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step39301 : Forces 14 118 11 [1,6,0,0,0,0,4,9,10,8,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a1ab4954cf2c518828c2),(312,p 0x1b356a1ab49344f2c518828c2),(625,p 0x1b356a16b4933cb2c418820c2)] ?_
  decide +kernel

theorem step39302 : Forces 14 118 11 [1,6,0,0,0,0,4,9,0,8,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21073 : Forces 14 118 10 [1,6,0,0,0,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39297⟩, step39298⟩, step39299⟩, step39300⟩, True.intro⟩, True.intro⟩, step39301⟩, True.intro⟩, step39302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39303 : Forces 14 118 11 [1,6,0,0,0,0,4,0,9,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step39304 : Forces 14 118 11 [1,6,10,0,0,0,4,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step39305 : Forces 14 118 11 [1,6,0,10,0,0,4,0,9,8,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step75078 : Forces 14 118 12 [1,6,0,0,10,0,4,0,9,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75079 : Forces 14 118 12 [1,6,11,0,10,0,4,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step75080 : Forces 14 118 12 [1,6,0,11,10,0,4,0,9,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step75081 : Forces 14 118 12 [1,6,0,0,10,11,4,0,9,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e250610828f2c518828c2),(555,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step75082 : Forces 14 118 12 [1,6,0,0,10,0,4,11,9,8,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a92628f2c518828c2),(556,p 0xd9ab50d5a4990628f2c518828c2),(370,p 0xd9ab50d5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step75083 : Forces 14 118 12 [1,6,0,0,10,0,4,0,9,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39306 : Forces 14 118 11 [1,6,0,0,10,0,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step75078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75079⟩, step75080⟩, True.intro⟩, step75081⟩, True.intro⟩, step75082⟩, True.intro⟩, True.intro⟩, step75083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75084 : Forces 14 118 12 [1,6,0,0,0,10,4,0,9,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step75085 : Forces 14 118 12 [1,6,11,0,0,10,4,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step75086 : Forces 14 118 12 [1,6,0,11,0,10,4,0,9,8,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad435692a520e290622394834518828c2),(555,p 0x366ad435692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step75087 : Forces 14 118 12 [1,6,0,0,11,10,4,0,9,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e250610828f2c518828c2),(555,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step75088 : Forces 14 118 12 [1,6,0,0,0,10,4,11,9,8,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a85ad244f2c418820c2),(526,p 0x6cd5a85ad244f24418820c2),(264,p 0x366ad444f24418820c2),(263,p 0x366ad43cd24418820c2),(263,p 0x3662d43cb24318818c2)] ?_
  decide +kernel

theorem step75089 : Forces 14 118 12 [1,6,0,0,0,10,4,0,9,8,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39307 : Forces 14 118 11 [1,6,0,0,0,10,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step75084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75085⟩, step75086⟩, step75087⟩, True.intro⟩, True.intro⟩, step75088⟩, True.intro⟩, True.intro⟩, step75089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39308 : Forces 14 118 11 [1,6,0,0,0,0,4,10,9,8,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a1ab4954cf2c518828c2),(312,p 0x1b356a1ab49344f2c518828c2),(625,p 0x1b356a16b4933cb2c418820c2)] ?_
  decide +kernel

theorem step39309 : Forces 14 118 11 [1,6,0,0,0,0,4,0,9,8,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step21074 : Forces 14 118 10 [1,6,0,0,0,0,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step39303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39304⟩, step39305⟩, step39306⟩, step39307⟩, True.intro⟩, step39308⟩, True.intro⟩, True.intro⟩, step39309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21075 : Forces 14 118 10 [1,6,0,0,0,0,4,0,0,8,9,3,2] [] Required := by
  refine priced 16 [(1,p 0x36b94839144d2c418820c2),(3,p 0x2a890838f34b1c318818c2)] ?_
  decide +kernel

end Pure14L118
