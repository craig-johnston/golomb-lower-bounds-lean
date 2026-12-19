import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22519 : Forces 14 118 10 [3,1,0,0,0,0,6,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step22520 : Forces 14 118 10 [3,1,9,0,0,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6a94940949c8a258a41842082102),(1428,p 0x5d54c94a06962108)] ?_
  decide +kernel

theorem step42499 : Forces 14 118 11 [3,1,0,9,0,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step42500 : Forces 14 118 11 [3,1,10,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step42501 : Forces 14 118 11 [3,1,0,9,10,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831439882c518828c2),(741,p 0x6db5ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step42502 : Forces 14 118 11 [3,1,0,9,0,10,6,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x6db5ca4a0524e25262239482c518820c2),(526,p 0x6db5ca4a04a4e252622394824418820c2),(527,p 0x6db54a4a04a4e25261e314824418820c2),(263,p 0x36caa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step81186 : Forces 14 118 12 [3,1,0,9,0,0,6,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81187 : Forces 14 118 12 [3,1,11,9,0,0,6,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step81188 : Forces 14 118 12 [3,1,0,9,11,0,6,8,10,0,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x36d9aa48b520528e4c831439882c518828c2),(741,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step129285 : Forces 14 118 13 [3,1,0,9,0,11,6,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129286 : Forces 14 118 13 [3,1,12,9,0,11,6,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step129287 : Forces 14 118 13 [3,1,0,9,12,11,6,8,10,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step129288 : Forces 14 118 13 [3,1,0,9,0,11,6,8,10,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129289 : Forces 14 118 13 [3,1,0,9,0,11,6,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step81189 : Forces 14 118 12 [3,1,0,9,0,11,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129286⟩, True.intro⟩, step129287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129288⟩, step129289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81190 : Forces 14 118 12 [3,1,0,9,0,0,6,8,10,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step81191 : Forces 14 118 12 [3,1,0,9,0,0,6,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42503 : Forces 14 118 11 [3,1,0,9,0,0,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81187⟩, True.intro⟩, step81188⟩, step81189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81190⟩, step81191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42504 : Forces 14 118 11 [3,1,0,9,0,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step81192 : Forces 14 118 12 [3,1,0,9,0,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step81193 : Forces 14 118 12 [3,1,11,9,0,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129290 : Forces 14 118 13 [3,1,0,9,11,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129291 : Forces 14 118 13 [3,1,12,9,11,0,6,8,0,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d96940a49c99062873103186),(2,p 0x1b54a4a04a4e4473143188),(2,p 0x55325281e318a)] ?_
  decide +kernel

theorem step158778 : Forces 14 118 14 [3,1,0,9,11,12,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158779 : Forces 14 118 14 [3,1,13,9,11,12,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184657 : Forces 14 118 17 [3,1,0,9,11,12,6,8,13,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184658 : Forces 14 118 17 [3,1,16,9,11,12,6,8,13,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184659 : Forces 14 118 17 [3,1,0,9,11,12,6,8,13,16,10,5,2] [] Required := by
  refine collision 5 8 9 11 26 ?_
  decide +kernel

theorem step180333 : Forces 14 118 16 [3,1,0,9,11,12,6,8,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step184657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172729 : Forces 14 118 15 [3,1,0,9,11,12,6,8,13,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180333
  decide +kernel

theorem step158780 : Forces 14 118 14 [3,1,0,9,11,12,6,8,13,0,10,5,2] [] Required := by
  refine advance 6 8 ?_ step172729
  decide +kernel

theorem step158781 : Forces 14 118 14 [3,1,0,9,11,12,6,8,0,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step129292 : Forces 14 118 13 [3,1,0,9,11,12,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step158778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158780⟩, step158781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129293 : Forces 14 118 13 [3,1,0,9,11,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step129294 : Forces 14 118 13 [3,1,0,9,11,0,6,8,0,12,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e4c831439882c518828c2),(953,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step81194 : Forces 14 118 12 [3,1,0,9,11,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step129290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129291⟩, True.intro⟩, True.intro⟩, step129292⟩, True.intro⟩, True.intro⟩, step129293⟩, step129294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81195 : Forces 14 118 12 [3,1,0,9,0,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step129295 : Forces 14 118 13 [3,1,0,9,0,0,6,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129296 : Forces 14 118 13 [3,1,12,9,0,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step158782 : Forces 14 118 14 [3,1,0,9,12,0,6,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158783 : Forces 14 118 14 [3,1,13,9,12,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158784 : Forces 14 118 14 [3,1,0,9,12,13,6,8,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step158785 : Forces 14 118 14 [3,1,0,9,12,0,6,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129297 : Forces 14 118 13 [3,1,0,9,12,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step158782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158783⟩, True.intro⟩, True.intro⟩, step158784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158786 : Forces 14 118 14 [3,1,0,9,0,12,6,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158787 : Forces 14 118 14 [3,1,13,9,0,12,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158788 : Forces 14 118 14 [3,1,0,9,13,12,6,8,11,0,10,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step158789 : Forces 14 118 14 [3,1,0,9,0,12,6,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step129298 : Forces 14 118 13 [3,1,0,9,0,12,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step158786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158787⟩, True.intro⟩, step158788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129299 : Forces 14 118 13 [3,1,0,9,0,0,6,8,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step81196 : Forces 14 118 12 [3,1,0,9,0,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step129295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129296⟩, True.intro⟩, step129297⟩, step129298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81197 : Forces 14 118 12 [3,1,0,9,0,0,6,8,0,11,10,5,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a239482c518828c2),(641,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step42505 : Forces 14 118 11 [3,1,0,9,0,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step81192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81193⟩, True.intro⟩, step81194⟩, step81195⟩, True.intro⟩, True.intro⟩, step81196⟩, step81197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22521 : Forces 14 118 10 [3,1,0,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42500⟩, True.intro⟩, step42501⟩, step42502⟩, True.intro⟩, True.intro⟩, step42503⟩, step42504⟩, step42505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42506 : Forces 14 118 11 [3,1,0,0,9,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step42507 : Forces 14 118 11 [3,1,10,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step42508 : Forces 14 118 11 [3,1,0,10,9,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831439882c518828c2),(741,p 0x6db5ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step42509 : Forces 14 118 11 [3,1,0,0,9,10,6,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x36dae5250292712930f2c518820c2),(588,p 0x1b6d5292812938d24418820c2),(589,p 0x1b5d5252812938b1c318818c2)] ?_
  decide +kernel

theorem step81198 : Forces 14 118 12 [3,1,0,0,9,0,6,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81199 : Forces 14 118 12 [3,1,11,0,9,0,6,8,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x36d96a48a520528e4c831468a41852082902),(477,p 0xd94a5073182108),(476,p 0xb94a5073182108),(476,p 0xb94a5063182108),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step81200 : Forces 14 118 12 [3,1,0,11,9,0,6,8,10,0,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x36d9aa48b520528e4c831439882c518828c2),(741,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step81201 : Forces 14 118 12 [3,1,0,0,9,11,6,8,10,0,0,5,2] [] Required := by
  refine priced 10004 [(179,p 0x1b6cd5246290294714a3113c718830c2),(178,p 0x1b6cd5246290294714a31134618830c2),(179,p 0x1b6cd5245a90294714a31134618830c2),(1071,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step81202 : Forces 14 118 12 [3,1,0,0,9,0,6,8,10,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81203 : Forces 14 118 12 [3,1,0,0,9,0,6,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42510 : Forces 14 118 11 [3,1,0,0,9,0,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81199⟩, step81200⟩, True.intro⟩, step81201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81202⟩, step81203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81204 : Forces 14 118 12 [3,1,0,0,9,0,6,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81205 : Forces 14 118 12 [3,1,11,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a04a4e44731458841842082102),(1053,p 0x94a4318c)] ?_
  decide +kernel

theorem step81206 : Forces 14 118 12 [3,1,0,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step129300 : Forces 14 118 13 [3,1,0,0,9,11,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129301 : Forces 14 118 13 [3,1,12,0,9,11,6,8,0,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938949868a41852082102),(1,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step129302 : Forces 14 118 13 [3,1,0,12,9,11,6,8,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129303 : Forces 14 118 13 [3,1,0,0,9,11,6,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step129304 : Forces 14 118 13 [3,1,0,0,9,11,6,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step81207 : Forces 14 118 12 [3,1,0,0,9,11,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129301⟩, step129302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129303⟩, True.intro⟩, step129304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81208 : Forces 14 118 12 [3,1,0,0,9,0,6,8,11,10,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81209 : Forces 14 118 12 [3,1,0,0,9,0,6,8,0,10,11,5,2] [] Required := by
  refine priced 9999 [(526,p 0xd96940a49c990628f2c518828c2),(1053,p 0xa92940949c88e628b24418818c2)] ?_
  decide +kernel

theorem step42511 : Forces 14 118 11 [3,1,0,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step81204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81205⟩, step81206⟩, True.intro⟩, step81207⟩, True.intro⟩, True.intro⟩, step81208⟩, True.intro⟩, step81209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81210 : Forces 14 118 12 [3,1,0,0,9,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81211 : Forces 14 118 12 [3,1,11,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129305 : Forces 14 118 13 [3,1,0,11,9,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129306 : Forces 14 118 13 [3,1,12,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine priced 10001 [(376,p 0x1b6cb4a0524e4c83143988),(422,p 0x1b64a4a0524e4c83143988),(94,p 0x1b5c94a04a4e4473143188),(235,p 0xcaa4a50252722398a),(141,p 0x5d5252822398a),(47,p 0x55325281e318a),(93,p 0x5494a4398c),(47,p 0x94a4318c)] ?_
  decide +kernel

theorem step158790 : Forces 14 118 14 [3,1,0,11,9,12,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158791 : Forces 14 118 14 [3,1,13,11,9,12,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158792 : Forces 14 118 14 [3,1,0,11,9,12,6,8,13,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step158793 : Forces 14 118 14 [3,1,0,11,9,12,6,8,0,13,10,5,2] [] Required := by
  refine priced 9999 [(526,p 0xd96940a49c4a4c2c518828c2),(1053,p 0x5494a04a4e24418818c2)] ?_
  decide +kernel

theorem step129307 : Forces 14 118 13 [3,1,0,11,9,12,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step158790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158792⟩, step158793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129308 : Forces 14 118 13 [3,1,0,11,9,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step158794 : Forces 14 118 14 [3,1,0,11,9,0,6,8,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step158795 : Forces 14 118 14 [3,1,13,11,9,0,6,8,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158796 : Forces 14 118 14 [3,1,0,11,9,13,6,8,0,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step158797 : Forces 14 118 14 [3,1,0,11,9,0,6,8,13,12,10,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step129309 : Forces 14 118 13 [3,1,0,11,9,0,6,8,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step158794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158795⟩, True.intro⟩, True.intro⟩, step158796⟩, True.intro⟩, True.intro⟩, step158797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81212 : Forces 14 118 12 [3,1,0,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step129305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129306⟩, True.intro⟩, True.intro⟩, step129307⟩, True.intro⟩, True.intro⟩, step129308⟩, step129309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81213 : Forces 14 118 12 [3,1,0,0,9,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step129310 : Forces 14 118 13 [3,1,0,0,9,0,6,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step129311 : Forces 14 118 13 [3,1,12,0,9,0,6,8,11,0,10,5,2] [] Required := by
  refine priced 2 [(2,p 0xa5282108)] ?_
  decide +kernel

theorem step158798 : Forces 14 118 14 [3,1,0,12,9,0,6,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158799 : Forces 14 118 14 [3,1,13,12,9,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158800 : Forces 14 118 14 [3,1,0,12,9,13,6,8,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step158801 : Forces 14 118 14 [3,1,0,12,9,0,6,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129312 : Forces 14 118 13 [3,1,0,12,9,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step158798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158799⟩, True.intro⟩, True.intro⟩, step158800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129313 : Forces 14 118 13 [3,1,0,0,9,12,6,8,11,0,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step129314 : Forces 14 118 13 [3,1,0,0,9,0,6,8,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step81214 : Forces 14 118 12 [3,1,0,0,9,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step129310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129311⟩, step129312⟩, True.intro⟩, step129313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81215 : Forces 14 118 12 [3,1,0,0,9,0,6,8,0,11,10,5,2] [] Required := by
  refine priced 9999 [(526,p 0xd96940a49c990628f2c518828c2),(1053,p 0xa92940949c88e628b24418818c2)] ?_
  decide +kernel

theorem step42512 : Forces 14 118 11 [3,1,0,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step81210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81211⟩, step81212⟩, True.intro⟩, step81213⟩, True.intro⟩, True.intro⟩, step81214⟩, step81215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22522 : Forces 14 118 10 [3,1,0,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42507⟩, step42508⟩, True.intro⟩, step42509⟩, True.intro⟩, True.intro⟩, step42510⟩, step42511⟩, step42512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22523 : Forces 14 118 10 [3,1,0,0,0,9,6,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(345,p 0xdb6b94940a49c4a4c44f2c518820c2),(345,p 0xdb6b94940a49c4a4c44f24418820c2),(344,p 0xdb6a94940949c4a4c44d24418820c2),(345,p 0x6db54a4a04a4e3cd24418820c2),(345,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step42513 : Forces 14 118 11 [3,1,0,0,0,0,6,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step42514 : Forces 14 118 11 [3,1,10,0,0,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step81216 : Forces 14 118 12 [3,1,0,10,0,0,6,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81217 : Forces 14 118 12 [3,1,11,10,0,0,6,8,9,0,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0x36d9aa48b520528e4d11ca40a51852882942),(422,p 0x36d98a48a520528e4d11ca40a51852882942),(94,p 0x1b6cb52489e3148),(235,p 0x1b64a52489e2948),(141,p 0x6d7294922394a),(47,p 0x1b294a1e314a),(93,p 0x1b294a1e294a),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step129315 : Forces 14 118 13 [3,1,0,10,11,0,6,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129316 : Forces 14 118 13 [3,1,12,10,11,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step129317 : Forces 14 118 13 [3,1,0,10,11,12,6,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step129318 : Forces 14 118 13 [3,1,0,10,11,0,6,8,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step129319 : Forces 14 118 13 [3,1,0,10,11,0,6,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step81218 : Forces 14 118 12 [3,1,0,10,11,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129316⟩, True.intro⟩, True.intro⟩, step129317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129318⟩, step129319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81219 : Forces 14 118 12 [3,1,0,10,0,11,6,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step81220 : Forces 14 118 12 [3,1,0,10,0,0,6,8,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step129320 : Forces 14 118 13 [3,1,0,10,0,0,6,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129321 : Forces 14 118 13 [3,1,12,10,0,0,6,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step158802 : Forces 14 118 14 [3,1,0,10,12,0,6,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158803 : Forces 14 118 14 [3,1,13,10,12,0,6,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step180334 : Forces 14 118 16 [3,1,0,10,12,13,6,8,9,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180335 : Forces 14 118 16 [3,1,15,10,12,13,6,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step180336 : Forces 14 118 16 [3,1,0,10,12,13,6,8,9,15,11,5,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step172730 : Forces 14 118 15 [3,1,0,10,12,13,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step180334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158804 : Forces 14 118 14 [3,1,0,10,12,13,6,8,9,0,11,5,2] [] Required := by
  refine advance 6 8 ?_ step172730
  decide +kernel

theorem step158805 : Forces 14 118 14 [3,1,0,10,12,0,6,8,9,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step129322 : Forces 14 118 13 [3,1,0,10,12,0,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step158802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158803⟩, True.intro⟩, True.intro⟩, step158804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129323 : Forces 14 118 13 [3,1,0,10,0,12,6,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step129324 : Forces 14 118 13 [3,1,0,10,0,0,6,8,9,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step81221 : Forces 14 118 12 [3,1,0,10,0,0,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step129320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129321⟩, True.intro⟩, step129322⟩, step129323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42515 : Forces 14 118 11 [3,1,0,10,0,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81217⟩, True.intro⟩, step81218⟩, step81219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81220⟩, step81221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81222 : Forces 14 118 12 [3,1,0,0,10,0,6,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81223 : Forces 14 118 12 [3,1,11,0,10,0,6,8,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x36d96a48a520528e4c831468a41852082902),(477,p 0xd94a5073182108),(476,p 0xb94a5073182108),(476,p 0xb94a5063182108),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step81224 : Forces 14 118 12 [3,1,0,11,10,0,6,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(635,p 0x36d9aa48b520528e4c831439882c518828c2),(317,p 0x36d96a48a520528e4c831439882c518828c2),(477,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step81225 : Forces 14 118 12 [3,1,0,0,10,11,6,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step81226 : Forces 14 118 12 [3,1,0,0,10,0,6,8,9,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81227 : Forces 14 118 12 [3,1,0,0,10,0,6,8,9,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c990628f2c518828c2),(834,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step42516 : Forces 14 118 11 [3,1,0,0,10,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81223⟩, step81224⟩, True.intro⟩, step81225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81226⟩, step81227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42517 : Forces 14 118 11 [3,1,0,0,0,10,6,8,9,0,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1b6cb524529044d24418820c2),(834,p 0x1b64a524529044d24418820c2)] ?_
  decide +kernel

theorem step42518 : Forces 14 118 11 [3,1,0,0,0,0,6,8,9,10,0,5,2] [] Required := by
  refine priced 10000 [(376,p 0x366ad4356916b41344f2c518828c2),(422,p 0x1b356a18b49344f2c518828c2),(94,p 0x1b356a16b4913cd24418820c2),(235,p 0xd98b5113cb24418820c2),(141,p 0xd96b5113c91c318818c2),(47,p 0x1ab58f3491c318818c2),(93,p 0x1ab58f2c91c318818c2),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step42519 : Forces 14 118 11 [3,1,0,0,0,0,6,8,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22524 : Forces 14 118 10 [3,1,0,0,0,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42514⟩, step42515⟩, step42516⟩, step42517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42518⟩, step42519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42520 : Forces 14 118 11 [3,1,0,0,0,0,6,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step42521 : Forces 14 118 11 [3,1,10,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step42522 : Forces 14 118 11 [3,1,0,10,0,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step81228 : Forces 14 118 12 [3,1,0,0,10,0,6,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81229 : Forces 14 118 12 [3,1,11,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a04a4e44731458841842082102),(1053,p 0x94a4318c)] ?_
  decide +kernel

theorem step81230 : Forces 14 118 12 [3,1,0,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 9999 [(333,p 0x366ad46cb4a0524e4c831439882c518828c2),(334,p 0x366ad464a4a0524e4c831439882c518828c2),(666,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step81231 : Forces 14 118 12 [3,1,0,0,10,11,6,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930d24418820c2),(834,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step81232 : Forces 14 118 12 [3,1,0,0,10,0,6,8,11,9,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81233 : Forces 14 118 12 [3,1,0,0,10,0,6,8,0,9,11,5,2] [] Required := by
  refine priced 9999 [(526,p 0xd96940a49c990628f2c518828c2),(1053,p 0xa92940949c88e628b24418818c2)] ?_
  decide +kernel

theorem step42523 : Forces 14 118 11 [3,1,0,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step81228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81229⟩, step81230⟩, True.intro⟩, step81231⟩, True.intro⟩, True.intro⟩, step81232⟩, True.intro⟩, step81233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42524 : Forces 14 118 11 [3,1,0,0,0,10,6,8,0,9,0,5,2] [] Required := by
  refine priced 9996 [(123,p 0x6cd5a8d96940a49c524c4d134618830c2),(494,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(618,p 0x366ad454a4a04a4e44d24418820c2),(246,p 0x366ad454a4a04a4e3cd24418820c2),(124,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step42525 : Forces 14 118 11 [3,1,0,0,0,0,6,8,10,9,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab49344f2c518828c2),(357,p 0xd98b5113cb24418820c2),(358,p 0xd98b5113cb24318818c2)] ?_
  decide +kernel

theorem step42526 : Forces 14 118 11 [3,1,0,0,0,0,6,8,0,9,10,5,2] [] Required := by
  refine priced 10002 [(68,p 0x1b35281a93974d12c518828c2),(136,p 0x1b352816939344d2c518828c2),(1225,p 0x1529281293913cd24418820c2),(136,p 0x1529281293913cb24418820c2)] ?_
  decide +kernel

theorem step22525 : Forces 14 118 10 [3,1,0,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42521⟩, step42522⟩, step42523⟩, step42524⟩, True.intro⟩, True.intro⟩, step42525⟩, True.intro⟩, step42526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22526 : Forces 14 118 10 [3,1,0,0,0,0,6,8,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step12145 : Forces 14 118 9 [3,1,0,0,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22520⟩, step22521⟩, step22522⟩, step22523⟩, True.intro⟩, True.intro⟩, step22524⟩, step22525⟩, step22526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22527 : Forces 14 118 10 [3,1,0,0,0,0,6,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step22528 : Forces 14 118 10 [3,1,9,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(299,p 0xdb66a9254a41c9a278a41852082902),(298,p 0xdb66a9254a41c99e68a41852082902),(746,p 0xdae52924c941c79e58841842082102),(150,p 0xbaa52924c841c7962108),(447,p 0xb94a5084207962108),(1045,p 0x2e529421081a294a)] ?_
  decide +kernel

end Pure14L118
