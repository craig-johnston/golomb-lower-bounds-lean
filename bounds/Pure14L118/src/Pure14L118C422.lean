import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31840 : Forces 14 118 11 [1,3,0,0,6,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step58878 : Forces 14 118 12 [1,3,10,0,6,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step58879 : Forces 14 118 12 [1,3,10,11,6,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step58880 : Forces 14 118 12 [1,3,10,0,6,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100987 : Forces 14 118 13 [1,3,10,0,6,0,9,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step100988 : Forces 14 118 13 [1,3,10,12,6,0,9,8,11,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step100989 : Forces 14 118 13 [1,3,10,0,6,12,9,8,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step176049 : Forces 14 118 16 [1,3,10,0,6,0,9,8,11,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176050 : Forces 14 118 16 [1,3,10,15,6,0,9,8,11,12,0,5,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step182172 : Forces 14 118 17 [1,3,10,0,6,15,9,8,11,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182173 : Forces 14 118 17 [1,3,10,16,6,15,9,8,11,12,0,5,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step182174 : Forces 14 118 17 [1,3,10,0,6,15,9,8,11,12,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176051 : Forces 14 118 16 [1,3,10,0,6,15,9,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step182172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182175 : Forces 14 118 17 [1,3,10,0,6,0,9,8,11,12,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step182176 : Forces 14 118 17 [1,3,10,16,6,0,9,8,11,12,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step182177 : Forces 14 118 17 [1,3,10,0,6,16,9,8,11,12,15,5,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step176052 : Forces 14 118 16 [1,3,10,0,6,0,9,8,11,12,15,5,2] [] Required := by
  refine splitGap ?_ step182175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182176⟩, True.intro⟩, step182177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165602 : Forces 14 118 15 [1,3,10,0,6,0,9,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step176049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176050⟩, True.intro⟩, step176051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141497 : Forces 14 118 14 [1,3,10,0,6,0,9,8,11,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165602
  decide +kernel

theorem step100990 : Forces 14 118 13 [1,3,10,0,6,0,9,8,11,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141497
  decide +kernel

theorem step100991 : Forces 14 118 13 [1,3,10,0,6,0,9,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58881 : Forces 14 118 12 [1,3,10,0,6,0,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100988⟩, True.intro⟩, step100989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100990⟩, step100991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100992 : Forces 14 118 13 [1,3,10,0,6,0,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step100993 : Forces 14 118 13 [1,3,10,12,6,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step176053 : Forces 14 118 16 [1,3,10,0,6,12,9,8,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176054 : Forces 14 118 16 [1,3,10,15,6,12,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step182178 : Forces 14 118 17 [1,3,10,0,6,12,9,8,15,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182179 : Forces 14 118 17 [1,3,10,16,6,12,9,8,15,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step182180 : Forces 14 118 17 [1,3,10,0,6,12,9,8,15,11,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176055 : Forces 14 118 16 [1,3,10,0,6,12,9,8,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step182178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182181 : Forces 14 118 17 [1,3,10,0,6,12,9,8,0,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b2d2814938949878c41852082902),(2,p 0xa94940949c68841842082102),(2,p 0x4c94a02108)] ?_
  decide +kernel

theorem step182182 : Forces 14 118 17 [1,3,10,16,6,12,9,8,0,11,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step182183 : Forces 14 118 17 [1,3,10,0,6,12,9,8,16,11,15,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step176056 : Forces 14 118 16 [1,3,10,0,6,12,9,8,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step182181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165603 : Forces 14 118 15 [1,3,10,0,6,12,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step176053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176055⟩, True.intro⟩, step176056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141498 : Forces 14 118 14 [1,3,10,0,6,12,9,8,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165603
  decide +kernel

theorem step100994 : Forces 14 118 13 [1,3,10,0,6,12,9,8,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141498
  decide +kernel

theorem step176057 : Forces 14 118 16 [1,3,10,0,6,0,9,8,12,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176058 : Forces 14 118 16 [1,3,10,15,6,0,9,8,12,11,0,5,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step182184 : Forces 14 118 17 [1,3,10,0,6,15,9,8,12,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182185 : Forces 14 118 17 [1,3,10,16,6,15,9,8,12,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step182186 : Forces 14 118 17 [1,3,10,0,6,15,9,8,12,11,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176059 : Forces 14 118 16 [1,3,10,0,6,15,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step182184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176060 : Forces 14 118 16 [1,3,10,0,6,0,9,8,12,11,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165604 : Forces 14 118 15 [1,3,10,0,6,0,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step176057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176058⟩, True.intro⟩, step176059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141499 : Forces 14 118 14 [1,3,10,0,6,0,9,8,12,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165604
  decide +kernel

theorem step100995 : Forces 14 118 13 [1,3,10,0,6,0,9,8,12,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141499
  decide +kernel

theorem step100996 : Forces 14 118 13 [1,3,10,0,6,0,9,8,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58882 : Forces 14 118 12 [1,3,10,0,6,0,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100993⟩, True.intro⟩, step100994⟩, True.intro⟩, True.intro⟩, step100995⟩, True.intro⟩, step100996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58883 : Forces 14 118 12 [1,3,10,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step31841 : Forces 14 118 11 [1,3,10,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58879⟩, True.intro⟩, step58880⟩, True.intro⟩, True.intro⟩, step58881⟩, step58882⟩, step58883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58884 : Forces 14 118 12 [1,3,0,10,6,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step58885 : Forces 14 118 12 [1,3,11,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step58886 : Forces 14 118 12 [1,3,0,10,6,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100997 : Forces 14 118 13 [1,3,0,10,6,0,9,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100998 : Forces 14 118 13 [1,3,12,10,6,0,9,8,11,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step100999 : Forces 14 118 13 [1,3,0,10,6,12,9,8,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step141500 : Forces 14 118 14 [1,3,0,10,6,0,9,8,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step141501 : Forces 14 118 14 [1,3,13,10,6,0,9,8,11,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step141502 : Forces 14 118 14 [1,3,0,10,6,13,9,8,11,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141503 : Forces 14 118 14 [1,3,0,10,6,0,9,8,11,12,13,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step101000 : Forces 14 118 13 [1,3,0,10,6,0,9,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step141500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141501⟩, True.intro⟩, True.intro⟩, step141502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101001 : Forces 14 118 13 [1,3,0,10,6,0,9,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58887 : Forces 14 118 12 [1,3,0,10,6,0,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100998⟩, True.intro⟩, True.intro⟩, step100999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101000⟩, step101001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101002 : Forces 14 118 13 [1,3,0,10,6,0,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101003 : Forces 14 118 13 [1,3,12,10,6,0,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141504 : Forces 14 118 14 [1,3,0,10,6,12,9,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141505 : Forces 14 118 14 [1,3,13,10,6,12,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step141506 : Forces 14 118 14 [1,3,0,10,6,12,9,8,13,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141507 : Forces 14 118 14 [1,3,0,10,6,12,9,8,0,11,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101004 : Forces 14 118 13 [1,3,0,10,6,12,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step141504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141506⟩, True.intro⟩, step141507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141508 : Forces 14 118 14 [1,3,0,10,6,0,9,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step141509 : Forces 14 118 14 [1,3,13,10,6,0,9,8,12,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step141510 : Forces 14 118 14 [1,3,0,10,6,13,9,8,12,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step141511 : Forces 14 118 14 [1,3,0,10,6,0,9,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101005 : Forces 14 118 13 [1,3,0,10,6,0,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step141508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141509⟩, True.intro⟩, True.intro⟩, step141510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101006 : Forces 14 118 13 [1,3,0,10,6,0,9,8,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58888 : Forces 14 118 12 [1,3,0,10,6,0,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step101002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101003⟩, True.intro⟩, True.intro⟩, step101004⟩, True.intro⟩, True.intro⟩, step101005⟩, True.intro⟩, step101006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58889 : Forces 14 118 12 [1,3,0,10,6,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31842 : Forces 14 118 11 [1,3,0,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58885⟩, True.intro⟩, True.intro⟩, step58886⟩, True.intro⟩, True.intro⟩, step58887⟩, step58888⟩, step58889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58890 : Forces 14 118 12 [1,3,0,0,6,10,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step58891 : Forces 14 118 12 [1,3,11,0,6,10,9,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step58892 : Forces 14 118 12 [1,3,0,11,6,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step58893 : Forces 14 118 12 [1,3,0,0,6,10,9,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step101007 : Forces 14 118 13 [1,3,0,0,6,10,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step101008 : Forces 14 118 13 [1,3,12,0,6,10,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141512 : Forces 14 118 14 [1,3,0,12,6,10,9,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141513 : Forces 14 118 14 [1,3,13,12,6,10,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step141514 : Forces 14 118 14 [1,3,0,12,6,10,9,8,13,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step141515 : Forces 14 118 14 [1,3,0,12,6,10,9,8,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101009 : Forces 14 118 13 [1,3,0,12,6,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step141512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141514⟩, True.intro⟩, step141515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141516 : Forces 14 118 14 [1,3,0,0,6,10,9,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141517 : Forces 14 118 14 [1,3,13,0,6,10,9,8,12,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step141518 : Forces 14 118 14 [1,3,0,13,6,10,9,8,12,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step141519 : Forces 14 118 14 [1,3,0,0,6,10,9,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101010 : Forces 14 118 13 [1,3,0,0,6,10,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step141516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141517⟩, step141518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101011 : Forces 14 118 13 [1,3,0,0,6,10,9,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58894 : Forces 14 118 12 [1,3,0,0,6,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step101007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101008⟩, step101009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101010⟩, True.intro⟩, step101011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58895 : Forces 14 118 12 [1,3,0,0,6,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31843 : Forces 14 118 11 [1,3,0,0,6,10,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58891⟩, step58892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58893⟩, step58894⟩, step58895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58896 : Forces 14 118 12 [1,3,0,0,6,0,9,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step101012 : Forces 14 118 13 [1,3,11,0,6,0,9,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step101013 : Forces 14 118 13 [1,3,11,12,6,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step101014 : Forces 14 118 13 [1,3,11,0,6,12,9,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step141520 : Forces 14 118 14 [1,3,11,0,6,0,9,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141521 : Forces 14 118 14 [1,3,11,13,6,0,9,8,10,12,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step141522 : Forces 14 118 14 [1,3,11,0,6,13,9,8,10,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step141523 : Forces 14 118 14 [1,3,11,0,6,0,9,8,10,12,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step101015 : Forces 14 118 13 [1,3,11,0,6,0,9,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step141520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141521⟩, True.intro⟩, step141522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101016 : Forces 14 118 13 [1,3,11,0,6,0,9,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58897 : Forces 14 118 12 [1,3,11,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step101012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101013⟩, True.intro⟩, step101014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101015⟩, step101016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58898 : Forces 14 118 12 [1,3,0,11,6,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step58899 : Forces 14 118 12 [1,3,0,0,6,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step101017 : Forces 14 118 13 [1,3,0,0,6,0,9,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141524 : Forces 14 118 14 [1,3,12,0,6,0,9,8,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141525 : Forces 14 118 14 [1,3,12,13,6,0,9,8,10,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step165605 : Forces 14 118 15 [1,3,12,0,6,13,9,8,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165606 : Forces 14 118 15 [1,3,12,14,6,13,9,8,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step165607 : Forces 14 118 15 [1,3,12,0,6,13,9,8,10,11,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step141526 : Forces 14 118 14 [1,3,12,0,6,13,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step165605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141527 : Forces 14 118 14 [1,3,12,0,6,0,9,8,10,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step101018 : Forces 14 118 13 [1,3,12,0,6,0,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step141524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141525⟩, True.intro⟩, step141526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101019 : Forces 14 118 13 [1,3,0,12,6,0,9,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step101020 : Forces 14 118 13 [1,3,0,0,6,12,9,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step101021 : Forces 14 118 13 [1,3,0,0,6,0,9,8,10,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58900 : Forces 14 118 12 [1,3,0,0,6,0,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step101017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101018⟩, step101019⟩, True.intro⟩, step101020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58901 : Forces 14 118 12 [1,3,0,0,6,0,9,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31844 : Forces 14 118 11 [1,3,0,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58897⟩, step58898⟩, True.intro⟩, step58899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58900⟩, step58901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58902 : Forces 14 118 12 [1,3,0,0,6,0,9,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step101022 : Forces 14 118 13 [1,3,11,0,6,0,9,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step101023 : Forces 14 118 13 [1,3,11,12,6,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step141528 : Forces 14 118 14 [1,3,11,0,6,12,9,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141529 : Forces 14 118 14 [1,3,11,13,6,12,9,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step141530 : Forces 14 118 14 [1,3,11,0,6,12,9,8,13,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141531 : Forces 14 118 14 [1,3,11,0,6,12,9,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101024 : Forces 14 118 13 [1,3,11,0,6,12,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141530⟩, True.intro⟩, step141531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141532 : Forces 14 118 14 [1,3,11,0,6,0,9,8,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141533 : Forces 14 118 14 [1,3,11,13,6,0,9,8,12,10,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step141534 : Forces 14 118 14 [1,3,11,0,6,13,9,8,12,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step141535 : Forces 14 118 14 [1,3,11,0,6,0,9,8,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101025 : Forces 14 118 13 [1,3,11,0,6,0,9,8,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step141532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141533⟩, True.intro⟩, step141534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101026 : Forces 14 118 13 [1,3,11,0,6,0,9,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58903 : Forces 14 118 12 [1,3,11,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step101022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101023⟩, True.intro⟩, step101024⟩, True.intro⟩, True.intro⟩, step101025⟩, True.intro⟩, step101026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58904 : Forces 14 118 12 [1,3,0,11,6,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step58905 : Forces 14 118 12 [1,3,0,0,6,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step101027 : Forces 14 118 13 [1,3,0,0,6,0,9,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141536 : Forces 14 118 14 [1,3,12,0,6,0,9,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141537 : Forces 14 118 14 [1,3,12,13,6,0,9,8,11,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step141538 : Forces 14 118 14 [1,3,12,0,6,13,9,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141539 : Forces 14 118 14 [1,3,12,0,6,0,9,8,11,10,13,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step101028 : Forces 14 118 13 [1,3,12,0,6,0,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step141536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141537⟩, True.intro⟩, step141538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141540 : Forces 14 118 14 [1,3,0,12,6,0,9,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step141541 : Forces 14 118 14 [1,3,13,12,6,0,9,8,11,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step141542 : Forces 14 118 14 [1,3,0,12,6,13,9,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141543 : Forces 14 118 14 [1,3,0,12,6,0,9,8,11,10,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101029 : Forces 14 118 13 [1,3,0,12,6,0,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step141540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141541⟩, True.intro⟩, True.intro⟩, step141542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101030 : Forces 14 118 13 [1,3,0,0,6,12,9,8,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step101031 : Forces 14 118 13 [1,3,0,0,6,0,9,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58906 : Forces 14 118 12 [1,3,0,0,6,0,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step101027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101028⟩, step101029⟩, True.intro⟩, step101030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101032 : Forces 14 118 13 [1,3,0,0,6,0,9,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step101033 : Forces 14 118 13 [1,3,12,0,6,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101034 : Forces 14 118 13 [1,3,0,12,6,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step101035 : Forces 14 118 13 [1,3,0,0,6,12,9,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step101036 : Forces 14 118 13 [1,3,0,0,6,0,9,8,12,10,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step58907 : Forces 14 118 12 [1,3,0,0,6,0,9,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step101032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101033⟩, step101034⟩, True.intro⟩, step101035⟩, True.intro⟩, True.intro⟩, step101036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31845 : Forces 14 118 11 [1,3,0,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58903⟩, step58904⟩, True.intro⟩, step58905⟩, True.intro⟩, True.intro⟩, step58906⟩, True.intro⟩, step58907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31846 : Forces 14 118 11 [1,3,0,0,6,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17340 : Forces 14 118 10 [1,3,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31841⟩, step31842⟩, True.intro⟩, step31843⟩, True.intro⟩, True.intro⟩, step31844⟩, step31845⟩, step31846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31847 : Forces 14 118 11 [1,3,0,0,6,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step58908 : Forces 14 118 12 [1,3,10,0,6,0,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step58909 : Forces 14 118 12 [1,3,10,11,6,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step58910 : Forces 14 118 12 [1,3,10,0,6,11,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step101037 : Forces 14 118 13 [1,3,10,0,6,0,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step101038 : Forces 14 118 13 [1,3,10,12,6,0,11,8,9,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step101039 : Forces 14 118 13 [1,3,10,0,6,12,11,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step176061 : Forces 14 118 16 [1,3,10,0,6,0,11,8,9,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176062 : Forces 14 118 16 [1,3,10,15,6,0,11,8,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step176063 : Forces 14 118 16 [1,3,10,0,6,15,11,8,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step182187 : Forces 14 118 17 [1,3,10,0,6,0,11,8,9,12,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step182188 : Forces 14 118 17 [1,3,10,16,6,0,11,8,9,12,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step182189 : Forces 14 118 17 [1,3,10,0,6,16,11,8,9,12,15,5,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step176064 : Forces 14 118 16 [1,3,10,0,6,0,11,8,9,12,15,5,2] [] Required := by
  refine splitGap ?_ step182187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182188⟩, True.intro⟩, step182189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165608 : Forces 14 118 15 [1,3,10,0,6,0,11,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step176061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176062⟩, True.intro⟩, step176063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141544 : Forces 14 118 14 [1,3,10,0,6,0,11,8,9,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165608
  decide +kernel

theorem step101040 : Forces 14 118 13 [1,3,10,0,6,0,11,8,9,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141544
  decide +kernel

theorem step101041 : Forces 14 118 13 [1,3,10,0,6,0,11,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58911 : Forces 14 118 12 [1,3,10,0,6,0,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101038⟩, True.intro⟩, step101039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101040⟩, step101041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101042 : Forces 14 118 13 [1,3,10,0,6,0,0,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101043 : Forces 14 118 13 [1,3,10,12,6,0,0,8,9,11,0,5,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step176065 : Forces 14 118 16 [1,3,10,0,6,12,0,8,9,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176066 : Forces 14 118 16 [1,3,10,15,6,12,0,8,9,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182190 : Forces 14 118 17 [1,3,10,0,6,12,15,8,9,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182191 : Forces 14 118 17 [1,3,10,16,6,12,15,8,9,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step182192 : Forces 14 118 17 [1,3,10,0,6,12,15,8,9,11,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176067 : Forces 14 118 16 [1,3,10,0,6,12,15,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step182190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176068 : Forces 14 118 16 [1,3,10,0,6,12,0,8,9,11,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step165609 : Forces 14 118 15 [1,3,10,0,6,12,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step176065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176066⟩, True.intro⟩, True.intro⟩, step176067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141545 : Forces 14 118 14 [1,3,10,0,6,12,0,8,9,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165609
  decide +kernel

theorem step101044 : Forces 14 118 13 [1,3,10,0,6,12,0,8,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141545
  decide +kernel

theorem step101045 : Forces 14 118 13 [1,3,10,0,6,0,12,8,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101046 : Forces 14 118 13 [1,3,10,0,6,0,0,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58912 : Forces 14 118 12 [1,3,10,0,6,0,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step101042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101043⟩, True.intro⟩, step101044⟩, step101045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58913 : Forces 14 118 12 [1,3,10,0,6,0,0,8,9,0,11,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b2d4914a41344731468a41852082902),(3,p 0xb94a4913463142908),(1,p 0x14a5113463142908),(3,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step31848 : Forces 14 118 11 [1,3,10,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58909⟩, True.intro⟩, step58910⟩, step58911⟩, True.intro⟩, True.intro⟩, step58912⟩, step58913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58914 : Forces 14 118 12 [1,3,0,10,6,0,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step58915 : Forces 14 118 12 [1,3,11,10,6,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step58916 : Forces 14 118 12 [1,3,0,10,6,11,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step101047 : Forces 14 118 13 [1,3,0,10,6,0,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step101048 : Forces 14 118 13 [1,3,12,10,6,0,11,8,9,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step101049 : Forces 14 118 13 [1,3,0,10,6,12,11,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step141546 : Forces 14 118 14 [1,3,0,10,6,0,11,8,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step141547 : Forces 14 118 14 [1,3,13,10,6,0,11,8,9,12,0,5,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step141548 : Forces 14 118 14 [1,3,0,10,6,13,11,8,9,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step141549 : Forces 14 118 14 [1,3,0,10,6,0,11,8,9,12,13,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step101050 : Forces 14 118 13 [1,3,0,10,6,0,11,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step141546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141547⟩, True.intro⟩, True.intro⟩, step141548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101051 : Forces 14 118 13 [1,3,0,10,6,0,11,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58917 : Forces 14 118 12 [1,3,0,10,6,0,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101048⟩, True.intro⟩, True.intro⟩, step101049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101050⟩, step101051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58918 : Forces 14 118 12 [1,3,0,10,6,0,0,8,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58919 : Forces 14 118 12 [1,3,0,10,6,0,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31849 : Forces 14 118 11 [1,3,0,10,6,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58915⟩, True.intro⟩, True.intro⟩, step58916⟩, step58917⟩, True.intro⟩, True.intro⟩, step58918⟩, step58919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58920 : Forces 14 118 12 [1,3,0,0,6,10,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step101052 : Forces 14 118 13 [1,3,11,0,6,10,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step101053 : Forces 14 118 13 [1,3,11,12,6,10,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step141550 : Forces 14 118 14 [1,3,11,0,6,10,12,8,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step141551 : Forces 14 118 14 [1,3,11,13,6,10,12,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step141552 : Forces 14 118 14 [1,3,11,0,6,10,12,8,9,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step141553 : Forces 14 118 14 [1,3,11,0,6,10,12,8,9,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101054 : Forces 14 118 13 [1,3,11,0,6,10,12,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step141550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141552⟩, step141553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141554 : Forces 14 118 14 [1,3,11,0,6,10,0,8,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141555 : Forces 14 118 14 [1,3,11,13,6,10,0,8,9,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step141556 : Forces 14 118 14 [1,3,11,0,6,10,13,8,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141557 : Forces 14 118 14 [1,3,11,0,6,10,0,8,9,12,13,5,2] [] Required := by
  refine priced 9998 [(714,p 0xa92730939468c41862083102),(1429,p 0x839c2108)] ?_
  decide +kernel

theorem step101055 : Forces 14 118 13 [1,3,11,0,6,10,0,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step141554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141555⟩, True.intro⟩, True.intro⟩, step141556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101056 : Forces 14 118 13 [1,3,11,0,6,10,0,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58921 : Forces 14 118 12 [1,3,11,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101053⟩, True.intro⟩, True.intro⟩, step101054⟩, True.intro⟩, True.intro⟩, step101055⟩, step101056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58922 : Forces 14 118 12 [1,3,0,11,6,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step101057 : Forces 14 118 13 [1,3,0,0,6,10,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step101058 : Forces 14 118 13 [1,3,12,0,6,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101059 : Forces 14 118 13 [1,3,0,12,6,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step101060 : Forces 14 118 13 [1,3,0,0,6,10,11,8,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step101061 : Forces 14 118 13 [1,3,0,0,6,10,11,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58923 : Forces 14 118 12 [1,3,0,0,6,10,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101058⟩, step101059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101060⟩, step101061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101062 : Forces 14 118 13 [1,3,0,0,6,10,0,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101063 : Forces 14 118 13 [1,3,12,0,6,10,0,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101064 : Forces 14 118 13 [1,3,0,12,6,10,0,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step101065 : Forces 14 118 13 [1,3,0,0,6,10,12,8,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101066 : Forces 14 118 13 [1,3,0,0,6,10,0,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58924 : Forces 14 118 12 [1,3,0,0,6,10,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step101062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101063⟩, step101064⟩, True.intro⟩, True.intro⟩, step101065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58925 : Forces 14 118 12 [1,3,0,0,6,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31850 : Forces 14 118 11 [1,3,0,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58921⟩, step58922⟩, True.intro⟩, True.intro⟩, step58923⟩, True.intro⟩, True.intro⟩, step58924⟩, step58925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58926 : Forces 14 118 12 [1,3,0,0,6,0,10,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step101067 : Forces 14 118 13 [1,3,11,0,6,0,10,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step101068 : Forces 14 118 13 [1,3,11,12,6,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step101069 : Forces 14 118 13 [1,3,11,0,6,12,10,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141558 : Forces 14 118 14 [1,3,11,0,6,0,10,8,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141559 : Forces 14 118 14 [1,3,11,13,6,0,10,8,9,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step141560 : Forces 14 118 14 [1,3,11,0,6,13,10,8,9,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141561 : Forces 14 118 14 [1,3,11,0,6,0,10,8,9,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step101070 : Forces 14 118 13 [1,3,11,0,6,0,10,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step141558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141559⟩, True.intro⟩, step141560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101071 : Forces 14 118 13 [1,3,11,0,6,0,10,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58927 : Forces 14 118 12 [1,3,11,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101068⟩, True.intro⟩, step101069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101070⟩, step101071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58928 : Forces 14 118 12 [1,3,0,11,6,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step58929 : Forces 14 118 12 [1,3,0,0,6,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step101072 : Forces 14 118 13 [1,3,0,0,6,0,10,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141562 : Forces 14 118 14 [1,3,12,0,6,0,10,8,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141563 : Forces 14 118 14 [1,3,12,13,6,0,10,8,9,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step165610 : Forces 14 118 15 [1,3,12,0,6,13,10,8,9,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165611 : Forces 14 118 15 [1,3,12,14,6,13,10,8,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step165612 : Forces 14 118 15 [1,3,12,0,6,13,10,8,9,11,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step141564 : Forces 14 118 14 [1,3,12,0,6,13,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step165610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141565 : Forces 14 118 14 [1,3,12,0,6,0,10,8,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101073 : Forces 14 118 13 [1,3,12,0,6,0,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step141562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141563⟩, True.intro⟩, step141564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101074 : Forces 14 118 13 [1,3,0,12,6,0,10,8,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step101075 : Forces 14 118 13 [1,3,0,0,6,12,10,8,9,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step101076 : Forces 14 118 13 [1,3,0,0,6,0,10,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58930 : Forces 14 118 12 [1,3,0,0,6,0,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step101072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101073⟩, step101074⟩, True.intro⟩, step101075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58931 : Forces 14 118 12 [1,3,0,0,6,0,10,8,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31851 : Forces 14 118 11 [1,3,0,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58927⟩, step58928⟩, True.intro⟩, step58929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58930⟩, step58931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58932 : Forces 14 118 12 [1,3,0,0,6,0,0,8,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step101077 : Forces 14 118 13 [1,3,11,0,6,0,0,8,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101078 : Forces 14 118 13 [1,3,11,12,6,0,0,8,9,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step141566 : Forces 14 118 14 [1,3,11,0,6,12,0,8,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141567 : Forces 14 118 14 [1,3,11,13,6,12,0,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step182193 : Forces 14 118 17 [1,3,11,0,6,12,13,8,9,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182194 : Forces 14 118 17 [1,3,11,16,6,12,13,8,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step182195 : Forces 14 118 17 [1,3,11,0,6,12,13,8,9,10,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step176069 : Forces 14 118 16 [1,3,11,0,6,12,13,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step182193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165613 : Forces 14 118 15 [1,3,11,0,6,12,13,8,9,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176069
  decide +kernel

theorem step141568 : Forces 14 118 14 [1,3,11,0,6,12,13,8,9,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165613
  decide +kernel

theorem step141569 : Forces 14 118 14 [1,3,11,0,6,12,0,8,9,10,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101079 : Forces 14 118 13 [1,3,11,0,6,12,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step141566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141567⟩, True.intro⟩, True.intro⟩, step141568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141570 : Forces 14 118 14 [1,3,11,0,6,0,12,8,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141571 : Forces 14 118 14 [1,3,11,13,6,0,12,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step141572 : Forces 14 118 14 [1,3,11,0,6,13,12,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step141573 : Forces 14 118 14 [1,3,11,0,6,0,12,8,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101080 : Forces 14 118 13 [1,3,11,0,6,0,12,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step141570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141571⟩, True.intro⟩, step141572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101081 : Forces 14 118 13 [1,3,11,0,6,0,0,8,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58933 : Forces 14 118 12 [1,3,11,0,6,0,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step101077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101078⟩, True.intro⟩, step101079⟩, step101080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58934 : Forces 14 118 12 [1,3,0,11,6,0,0,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step58935 : Forces 14 118 12 [1,3,0,0,6,11,0,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step58936 : Forces 14 118 12 [1,3,0,0,6,0,11,8,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58937 : Forces 14 118 12 [1,3,0,0,6,0,0,8,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step31852 : Forces 14 118 11 [1,3,0,0,6,0,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step58932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58933⟩, step58934⟩, True.intro⟩, step58935⟩, step58936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31853 : Forces 14 118 11 [1,3,0,0,6,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17341 : Forces 14 118 10 [1,3,0,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31848⟩, step31849⟩, True.intro⟩, step31850⟩, step31851⟩, True.intro⟩, True.intro⟩, step31852⟩, step31853⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
