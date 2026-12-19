import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9440 : Forces 14 118 9 [1,4,0,0,0,0,3,0,7,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524b94839344f34518828c2),(2,p 0x366b166ca524a9283913cd24418820c2),(2,p 0xd9ac58a528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9441 : Forces 14 118 9 [1,4,8,0,0,0,3,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(312,p 0x1b358b366a9254a41c9a278a41852082902),(834,p 0x1b358b365a924c941c89e58841842082102),(521,p 0x1b358b2e52924c941c89e58841842082102),(104,p 0x1b358b2e52924c941c79e2108)] ?_
  decide +kernel

theorem step9442 : Forces 14 118 9 [1,4,0,8,0,0,3,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(185,p 0x1b358b366a925cb41c9a239482c518828c2),(556,p 0x1b358b366a9254a41c9a239482c518828c2),(185,p 0x1b358b365a924c941c99e394824418820c2),(370,p 0x1b358b2e52924c941c89e294824418820c2)] ?_
  decide +kernel

theorem step9443 : Forces 14 118 9 [1,4,0,0,8,0,3,0,7,0,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x1b358b366a9254a41c990628f2c518828c2),(1,p 0x1b358b2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step9444 : Forces 14 118 9 [1,4,0,0,0,8,3,0,7,0,6,0,2] [] Required := by
  refine priced 10001 [(294,p 0x1b358b366a9254941c4a0c44f2c518828c2),(294,p 0x1b358b365a924c941c4a0c3cf24418820c2),(588,p 0x1b358b365a924c941c4a0c3cd24418820c2),(295,p 0x1b358b2e5a924c941c420c3cb24318818c2),(294,p 0xd9ac597294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step9445 : Forces 14 118 9 [1,4,0,0,0,0,3,8,7,0,6,0,2] [] Required := by
  refine priced 10002 [(750,p 0x1b358b366a922d4816a3934cf2c518828c2),(42,p 0x6cd62cb94a49134b24418820c2),(125,p 0x1b358b14a51134b24318818c2),(500,p 0x1b358b14a50f2cb24318818c2),(125,p 0x1b358b14a50f2c91c318818c2),(125,p 0x366b16294a1e59218c6),(166,p 0x1ac6073182108)] ?_
  decide +kernel

theorem step9446 : Forces 14 118 9 [1,4,0,0,0,0,3,0,7,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624b94839344f34518828c2),(2,p 0xd9ac58d628a9283913cd24418820c2),(2,p 0x6cd62c990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18564 : Forces 14 118 10 [1,4,0,0,0,0,3,0,7,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step18565 : Forces 14 118 10 [1,4,9,0,0,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step66545 : Forces 14 118 12 [1,4,0,9,0,0,3,0,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66546 : Forces 14 118 12 [1,4,11,9,0,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step113116 : Forces 14 118 13 [1,4,0,9,11,0,3,0,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113117 : Forces 14 118 13 [1,4,12,9,11,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step113118 : Forces 14 118 13 [1,4,0,9,11,12,3,0,7,0,6,8,2] [] Required := by
  refine priced 16 [(1,p 0x6cd524a9483894184a0a2c518828c2),(1,p 0x365a924c941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113119 : Forces 14 118 13 [1,4,0,9,11,0,3,12,7,0,6,8,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e4c931439882c518828c2),(834,p 0xa528398c1c318818c2)] ?_
  decide +kernel

theorem step113120 : Forces 14 118 13 [1,4,0,9,11,0,3,0,7,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66547 : Forces 14 118 12 [1,4,0,9,11,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step113116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113117⟩, True.intro⟩, True.intro⟩, step113118⟩, True.intro⟩, step113119⟩, True.intro⟩, step113120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66548 : Forces 14 118 12 [1,4,0,9,0,11,3,0,7,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step66549 : Forces 14 118 12 [1,4,0,9,0,0,3,11,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step66550 : Forces 14 118 12 [1,4,0,9,0,0,3,0,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step34965 : Forces 14 118 11 [1,4,0,9,0,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step66545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66546⟩, True.intro⟩, step66547⟩, step66548⟩, True.intro⟩, step66549⟩, True.intro⟩, step66550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18566 : Forces 14 118 10 [1,4,0,9,0,0,3,0,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step34965
  decide +kernel

theorem step66551 : Forces 14 118 12 [1,4,0,0,9,0,3,0,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66552 : Forces 14 118 12 [1,4,11,0,9,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step113121 : Forces 14 118 13 [1,4,0,11,9,0,3,0,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113122 : Forces 14 118 13 [1,4,12,11,9,0,3,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step113123 : Forces 14 118 13 [1,4,0,11,9,12,3,0,7,0,6,8,2] [] Required := by
  refine priced 16 [(1,p 0x6cd524a9483894184a0a2c518828c2),(1,p 0x365a924c941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113124 : Forces 14 118 13 [1,4,0,11,9,0,3,12,7,0,6,8,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e4c931439882c518828c2),(834,p 0xa528398c1c318818c2)] ?_
  decide +kernel

theorem step113125 : Forces 14 118 13 [1,4,0,11,9,0,3,0,7,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66553 : Forces 14 118 12 [1,4,0,11,9,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step113121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113122⟩, True.intro⟩, True.intro⟩, step113123⟩, True.intro⟩, step113124⟩, True.intro⟩, step113125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66554 : Forces 14 118 12 [1,4,0,0,9,11,3,0,7,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step66555 : Forces 14 118 12 [1,4,0,0,9,0,3,11,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step66556 : Forces 14 118 12 [1,4,0,0,9,0,3,0,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step34966 : Forces 14 118 11 [1,4,0,0,9,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step66551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66552⟩, step66553⟩, True.intro⟩, step66554⟩, True.intro⟩, step66555⟩, True.intro⟩, step66556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18567 : Forces 14 118 10 [1,4,0,0,9,0,3,0,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step34966
  decide +kernel

theorem step18568 : Forces 14 118 10 [1,4,0,0,0,9,3,0,7,0,6,8,2] [] Required := by
  refine priced 10000 [(667,p 0x365a924c941c4a0c3cf24418820c2),(666,p 0x365a924c941c420c3cd24418820c2),(667,p 0x172949264a0e3cb1c318818c2)] ?_
  decide +kernel

theorem step18569 : Forces 14 118 10 [1,4,0,0,0,0,3,9,7,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step18570 : Forces 14 118 10 [1,4,0,0,0,0,3,0,7,9,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step9447 : Forces 14 118 9 [1,4,0,0,0,0,3,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step18564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18565⟩, step18566⟩, step18567⟩, step18568⟩, True.intro⟩, step18569⟩, True.intro⟩, step18570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3960 : Forces 14 118 8 [1,4,0,0,0,0,3,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step9440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9441⟩, step9442⟩, step9443⟩, step9444⟩, True.intro⟩, step9445⟩, True.intro⟩, step9446⟩, True.intro⟩, step9447⟩, True.intro⟩
  decide +kernel

theorem step3961 : Forces 14 118 8 [1,4,0,0,0,0,3,0,0,7,6,0,2] [] Required := by
  refine priced 10001 [(541,p 0x366b16358a36b94839344f34518828c2),(270,p 0x366b16358a2ea94839144d2c418820c2),(270,p 0x366b16358a2ea9283913cb24418820c2),(270,p 0x366b16358a2a89083913cb24318818c2)] ?_
  decide +kernel

theorem step9448 : Forces 14 118 9 [1,4,0,0,0,0,3,0,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step9449 : Forces 14 118 9 [1,4,8,0,0,0,3,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step34967 : Forces 14 118 11 [1,4,0,8,0,0,3,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step34968 : Forces 14 118 11 [1,4,10,8,0,0,3,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step66557 : Forces 14 118 12 [1,4,0,8,10,0,3,0,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66558 : Forces 14 118 12 [1,4,11,8,10,0,3,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step66559 : Forces 14 118 12 [1,4,0,8,10,11,3,0,0,0,6,7,2] [] Required := by
  refine priced 40 [(2,p 0xdb29928389418420a2c418820c2),(2,p 0xdae9928389418420a2c418820c2),(2,p 0x6d74c941c420c24418820c2),(1,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step113126 : Forces 14 118 13 [1,4,0,8,10,0,3,11,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step113127 : Forces 14 118 13 [1,4,12,8,10,0,3,11,0,0,6,7,2] [] Required := by
  refine priced 10001 [(376,p 0x1b6cb4a0524e4c83143988),(422,p 0x1b64a4a0524e4c83143988),(94,p 0x1b5c94a04a4e4473143188),(235,p 0xcaa4a50252722398a),(141,p 0x5d5252822398a),(47,p 0x55325281e318a),(93,p 0x5494a4398c),(47,p 0x94a4318c)] ?_
  decide +kernel

theorem step113128 : Forces 14 118 13 [1,4,0,8,10,12,3,11,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step183261 : Forces 14 118 17 [1,4,0,8,10,0,3,11,12,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step185704 : Forces 14 118 18 [1,4,16,8,10,0,3,11,12,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step185705 : Forces 14 118 18 [1,4,16,8,10,17,3,11,12,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step185706 : Forces 14 118 18 [1,4,16,8,10,0,3,11,12,17,6,7,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step183262 : Forces 14 118 17 [1,4,16,8,10,0,3,11,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step185704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183263 : Forces 14 118 17 [1,4,0,8,10,16,3,11,12,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step183264 : Forces 14 118 17 [1,4,0,8,10,0,3,11,12,16,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step177670 : Forces 14 118 16 [1,4,0,8,10,0,3,11,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step183261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183262⟩, True.intro⟩, True.intro⟩, step183263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168150 : Forces 14 118 15 [1,4,0,8,10,0,3,11,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177670
  decide +kernel

theorem step150420 : Forces 14 118 14 [1,4,0,8,10,0,3,11,12,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step168150
  decide +kernel

theorem step113129 : Forces 14 118 13 [1,4,0,8,10,0,3,11,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step150420
  decide +kernel

theorem step113130 : Forces 14 118 13 [1,4,0,8,10,0,3,11,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step66560 : Forces 14 118 12 [1,4,0,8,10,0,3,11,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step113126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113127⟩, True.intro⟩, True.intro⟩, step113128⟩, True.intro⟩, True.intro⟩, step113129⟩, step113130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113131 : Forces 14 118 13 [1,4,0,8,10,0,3,0,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113132 : Forces 14 118 13 [1,4,12,8,10,0,3,0,11,0,6,7,2] [] Required := by
  refine priced 10000 [(1071,p 0x1b35492a4a0e4483143988),(358,p 0x14a51121071e398a)] ?_
  decide +kernel

theorem step113133 : Forces 14 118 13 [1,4,0,8,10,12,3,0,11,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113134 : Forces 14 118 13 [1,4,0,8,10,0,3,12,11,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113135 : Forces 14 118 13 [1,4,0,8,10,0,3,0,11,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step66561 : Forces 14 118 12 [1,4,0,8,10,0,3,0,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step113131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113132⟩, True.intro⟩, True.intro⟩, step113133⟩, True.intro⟩, step113134⟩, True.intro⟩, step113135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66562 : Forces 14 118 12 [1,4,0,8,10,0,3,0,0,11,6,7,2] [] Required := by
  refine priced 10001 [(714,p 0xdaa520e4c831439882c518828c2),(357,p 0x553250722398a24418820c2),(358,p 0x553250722398a24318818c2)] ?_
  decide +kernel

theorem step34969 : Forces 14 118 11 [1,4,0,8,10,0,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step66557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66558⟩, True.intro⟩, True.intro⟩, step66559⟩, True.intro⟩, step66560⟩, step66561⟩, step66562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34970 : Forces 14 118 11 [1,4,0,8,0,10,3,0,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step34971 : Forces 14 118 11 [1,4,0,8,0,0,3,10,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step66563 : Forces 14 118 12 [1,4,0,8,0,0,3,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66564 : Forces 14 118 12 [1,4,11,8,0,0,3,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113136 : Forces 14 118 13 [1,4,0,8,11,0,3,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113137 : Forces 14 118 13 [1,4,12,8,11,0,3,0,10,0,6,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b35492a4a0e4483143988),(1,p 0xd94a49325071e398a),(1,p 0x16a51321071e398a),(2,p 0x4210)] ?_
  decide +kernel

theorem step113138 : Forces 14 118 13 [1,4,0,8,11,12,3,0,10,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113139 : Forces 14 118 13 [1,4,0,8,11,0,3,12,10,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113140 : Forces 14 118 13 [1,4,0,8,11,0,3,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66565 : Forces 14 118 12 [1,4,0,8,11,0,3,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step113136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113137⟩, True.intro⟩, True.intro⟩, step113138⟩, True.intro⟩, step113139⟩, True.intro⟩, step113140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66566 : Forces 14 118 12 [1,4,0,8,0,11,3,0,10,0,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step113141 : Forces 14 118 13 [1,4,0,8,0,0,3,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step113142 : Forces 14 118 13 [1,4,12,8,0,0,3,11,10,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step183265 : Forces 14 118 17 [1,4,0,8,12,0,3,11,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step183266 : Forces 14 118 17 [1,4,16,8,12,0,3,11,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185707 : Forces 14 118 18 [1,4,0,8,12,16,3,11,10,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185708 : Forces 14 118 18 [1,4,17,8,12,16,3,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step185709 : Forces 14 118 18 [1,4,0,8,12,16,3,11,10,17,6,7,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step183267 : Forces 14 118 17 [1,4,0,8,12,16,3,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step185707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183268 : Forces 14 118 17 [1,4,0,8,12,0,3,11,10,16,6,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step177671 : Forces 14 118 16 [1,4,0,8,12,0,3,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step183265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183266⟩, True.intro⟩, True.intro⟩, step183267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168151 : Forces 14 118 15 [1,4,0,8,12,0,3,11,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177671
  decide +kernel

theorem step150421 : Forces 14 118 14 [1,4,0,8,12,0,3,11,10,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step168151
  decide +kernel

theorem step113143 : Forces 14 118 13 [1,4,0,8,12,0,3,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step150421
  decide +kernel

theorem step113144 : Forces 14 118 13 [1,4,0,8,0,12,3,11,10,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113145 : Forces 14 118 13 [1,4,0,8,0,0,3,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step66567 : Forces 14 118 12 [1,4,0,8,0,0,3,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step113141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113142⟩, True.intro⟩, step113143⟩, step113144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66568 : Forces 14 118 12 [1,4,0,8,0,0,3,0,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step34972 : Forces 14 118 11 [1,4,0,8,0,0,3,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step66563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66564⟩, True.intro⟩, step66565⟩, step66566⟩, True.intro⟩, step66567⟩, True.intro⟩, step66568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34973 : Forces 14 118 11 [1,4,0,8,0,0,3,0,0,10,6,7,2] [] Required := by
  refine priced 10000 [(370,p 0x1b5cb41c9a241482c518828c2),(124,p 0x1954a41c9a239482c418820c2),(123,p 0x1754941c89e31482c418820c2),(494,p 0x174c941c89e31482c418820c2),(124,p 0x174c941c89e314824418820c2),(123,p 0x154c941c89e314824418820c2)] ?_
  decide +kernel

theorem step18571 : Forces 14 118 10 [1,4,0,8,0,0,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step34967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34968⟩, True.intro⟩, step34969⟩, step34970⟩, True.intro⟩, step34971⟩, step34972⟩, step34973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9450 : Forces 14 118 9 [1,4,0,8,0,0,3,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18571
  decide +kernel

theorem step34974 : Forces 14 118 11 [1,4,0,0,8,0,3,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step34975 : Forces 14 118 11 [1,4,10,0,8,0,3,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step66569 : Forces 14 118 12 [1,4,0,10,8,0,3,0,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66570 : Forces 14 118 12 [1,4,11,10,8,0,3,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step66571 : Forces 14 118 12 [1,4,0,10,8,11,3,0,0,0,6,7,2] [] Required := by
  refine priced 40 [(2,p 0xdb29928389418420a2c418820c2),(2,p 0xdae9928389418420a2c418820c2),(2,p 0x6d74c941c420c24418820c2),(1,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step113146 : Forces 14 118 13 [1,4,0,10,8,0,3,11,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step113147 : Forces 14 118 13 [1,4,12,10,8,0,3,11,0,0,6,7,2] [] Required := by
  refine priced 10001 [(376,p 0x1b6cb4a0524e4c83143988),(422,p 0x1b64a4a0524e4c83143988),(94,p 0x1b5c94a04a4e4473143188),(235,p 0xcaa4a50252722398a),(141,p 0x5d5252822398a),(47,p 0x55325281e318a),(93,p 0x5494a4398c),(47,p 0x94a4318c)] ?_
  decide +kernel

theorem step113148 : Forces 14 118 13 [1,4,0,10,8,12,3,11,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step183269 : Forces 14 118 17 [1,4,0,10,8,0,3,11,12,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step183270 : Forces 14 118 17 [1,4,16,10,8,0,3,11,12,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step185710 : Forces 14 118 18 [1,4,0,10,8,16,3,11,12,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185711 : Forces 14 118 18 [1,4,17,10,8,16,3,11,12,0,6,7,2] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step185712 : Forces 14 118 18 [1,4,0,10,8,16,3,11,12,17,6,7,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step183271 : Forces 14 118 17 [1,4,0,10,8,16,3,11,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step185710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183272 : Forces 14 118 17 [1,4,0,10,8,0,3,11,12,16,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step177672 : Forces 14 118 16 [1,4,0,10,8,0,3,11,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step183269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183270⟩, True.intro⟩, True.intro⟩, step183271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168152 : Forces 14 118 15 [1,4,0,10,8,0,3,11,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177672
  decide +kernel

theorem step150422 : Forces 14 118 14 [1,4,0,10,8,0,3,11,12,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step168152
  decide +kernel

theorem step113149 : Forces 14 118 13 [1,4,0,10,8,0,3,11,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step150422
  decide +kernel

theorem step113150 : Forces 14 118 13 [1,4,0,10,8,0,3,11,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step66572 : Forces 14 118 12 [1,4,0,10,8,0,3,11,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step113146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113147⟩, True.intro⟩, True.intro⟩, step113148⟩, True.intro⟩, True.intro⟩, step113149⟩, step113150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113151 : Forces 14 118 13 [1,4,0,10,8,0,3,0,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113152 : Forces 14 118 13 [1,4,12,10,8,0,3,0,11,0,6,7,2] [] Required := by
  refine priced 10000 [(1071,p 0x1b35492a4a0e4483143988),(358,p 0x14a51121071e398a)] ?_
  decide +kernel

theorem step113153 : Forces 14 118 13 [1,4,0,10,8,12,3,0,11,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113154 : Forces 14 118 13 [1,4,0,10,8,0,3,12,11,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113155 : Forces 14 118 13 [1,4,0,10,8,0,3,0,11,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step66573 : Forces 14 118 12 [1,4,0,10,8,0,3,0,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step113151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113152⟩, True.intro⟩, True.intro⟩, step113153⟩, True.intro⟩, step113154⟩, True.intro⟩, step113155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66574 : Forces 14 118 12 [1,4,0,10,8,0,3,0,0,11,6,7,2] [] Required := by
  refine priced 10001 [(714,p 0xdaa520e4c831439882c518828c2),(357,p 0x553250722398a24418820c2),(358,p 0x553250722398a24318818c2)] ?_
  decide +kernel

theorem step34976 : Forces 14 118 11 [1,4,0,10,8,0,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step66569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66570⟩, True.intro⟩, True.intro⟩, step66571⟩, True.intro⟩, step66572⟩, step66573⟩, step66574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34977 : Forces 14 118 11 [1,4,0,0,8,10,3,0,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step34978 : Forces 14 118 11 [1,4,0,0,8,0,3,10,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step66575 : Forces 14 118 12 [1,4,0,0,8,0,3,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66576 : Forces 14 118 12 [1,4,11,0,8,0,3,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113156 : Forces 14 118 13 [1,4,0,11,8,0,3,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113157 : Forces 14 118 13 [1,4,12,11,8,0,3,0,10,0,6,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b35492a4a0e4483143988),(1,p 0xd94a49325071e398a),(1,p 0x16a51321071e398a),(2,p 0x4210)] ?_
  decide +kernel

theorem step113158 : Forces 14 118 13 [1,4,0,11,8,12,3,0,10,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113159 : Forces 14 118 13 [1,4,0,11,8,0,3,12,10,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113160 : Forces 14 118 13 [1,4,0,11,8,0,3,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66577 : Forces 14 118 12 [1,4,0,11,8,0,3,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step113156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113157⟩, True.intro⟩, True.intro⟩, step113158⟩, True.intro⟩, step113159⟩, True.intro⟩, step113160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66578 : Forces 14 118 12 [1,4,0,0,8,11,3,0,10,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d49264a0e210610828f24418820c2),(1,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step113161 : Forces 14 118 13 [1,4,0,0,8,0,3,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step113162 : Forces 14 118 13 [1,4,12,0,8,0,3,11,10,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step183273 : Forces 14 118 17 [1,4,0,12,8,0,3,11,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step183274 : Forces 14 118 17 [1,4,16,12,8,0,3,11,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step183275 : Forces 14 118 17 [1,4,0,12,8,16,3,11,10,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step183276 : Forces 14 118 17 [1,4,0,12,8,0,3,11,10,16,6,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step177673 : Forces 14 118 16 [1,4,0,12,8,0,3,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step183273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183274⟩, True.intro⟩, True.intro⟩, step183275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168153 : Forces 14 118 15 [1,4,0,12,8,0,3,11,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177673
  decide +kernel

theorem step150423 : Forces 14 118 14 [1,4,0,12,8,0,3,11,10,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step168153
  decide +kernel

theorem step113163 : Forces 14 118 13 [1,4,0,12,8,0,3,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step150423
  decide +kernel

theorem step113164 : Forces 14 118 13 [1,4,0,0,8,12,3,11,10,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113165 : Forces 14 118 13 [1,4,0,0,8,0,3,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step66579 : Forces 14 118 12 [1,4,0,0,8,0,3,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step113161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113162⟩, step113163⟩, True.intro⟩, step113164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66580 : Forces 14 118 12 [1,4,0,0,8,0,3,0,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step34979 : Forces 14 118 11 [1,4,0,0,8,0,3,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step66575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66576⟩, step66577⟩, True.intro⟩, step66578⟩, True.intro⟩, step66579⟩, True.intro⟩, step66580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34980 : Forces 14 118 11 [1,4,0,0,8,0,3,0,0,10,6,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b5ca41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18572 : Forces 14 118 10 [1,4,0,0,8,0,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step34974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34975⟩, step34976⟩, True.intro⟩, step34977⟩, True.intro⟩, step34978⟩, step34979⟩, step34980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9451 : Forces 14 118 9 [1,4,0,0,8,0,3,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18572
  decide +kernel

theorem step9452 : Forces 14 118 9 [1,4,0,0,0,8,3,0,0,0,6,7,2] [] Required := by
  refine priced 73 [(4,p 0x6d74c941c4a0c44f2c418820c2),(1,p 0x6d74c941c4a0c44f24418820c2),(4,p 0x6d74c941c420c3cd24418820c2),(3,p 0x6d74c941c420c3cb24318818c2),(1,p 0x2a9a6420e3491c318818c2),(6,p 0x4a52)] ?_
  decide +kernel

theorem step9453 : Forces 14 118 9 [1,4,0,0,0,0,3,8,0,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940f2cb1c318818c2),(3334,p 0x5494a46962108)] ?_
  decide +kernel

theorem step34981 : Forces 14 118 11 [1,4,0,0,0,0,3,0,8,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step34982 : Forces 14 118 11 [1,4,10,0,0,0,3,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step66581 : Forces 14 118 12 [1,4,0,10,0,0,3,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66582 : Forces 14 118 12 [1,4,11,10,0,0,3,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113166 : Forces 14 118 13 [1,4,0,10,11,0,3,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113167 : Forces 14 118 13 [1,4,12,10,11,0,3,0,8,0,6,7,2] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4c83143988),(715,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step113168 : Forces 14 118 13 [1,4,0,10,11,12,3,0,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113169 : Forces 14 118 13 [1,4,0,10,11,0,3,12,8,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113170 : Forces 14 118 13 [1,4,0,10,11,0,3,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66583 : Forces 14 118 12 [1,4,0,10,11,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step113166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113167⟩, True.intro⟩, True.intro⟩, step113168⟩, True.intro⟩, step113169⟩, True.intro⟩, step113170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66584 : Forces 14 118 12 [1,4,0,10,0,11,3,0,8,0,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step66585 : Forces 14 118 12 [1,4,0,10,0,0,3,11,8,0,6,7,2] [] Required := by
  refine priced 9999 [(714,p 0x1b354916a40b51c9a239482c518828c2),(1072,p 0xa52879629481c318818c2),(357,p 0x52943c529418c6),(357,p 0x1e294a)] ?_
  decide +kernel

theorem step66586 : Forces 14 118 12 [1,4,0,10,0,0,3,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step34983 : Forces 14 118 11 [1,4,0,10,0,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step66581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66582⟩, True.intro⟩, step66583⟩, step66584⟩, True.intro⟩, step66585⟩, True.intro⟩, step66586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66587 : Forces 14 118 12 [1,4,0,0,10,0,3,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66588 : Forces 14 118 12 [1,4,11,0,10,0,3,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113171 : Forces 14 118 13 [1,4,0,11,10,0,3,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113172 : Forces 14 118 13 [1,4,12,11,10,0,3,0,8,0,6,7,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113173 : Forces 14 118 13 [1,4,0,11,10,12,3,0,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113174 : Forces 14 118 13 [1,4,0,11,10,0,3,12,8,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113175 : Forces 14 118 13 [1,4,0,11,10,0,3,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66589 : Forces 14 118 12 [1,4,0,11,10,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step113171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113172⟩, True.intro⟩, True.intro⟩, step113173⟩, True.intro⟩, step113174⟩, True.intro⟩, step113175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113176 : Forces 14 118 13 [1,4,0,0,10,11,3,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step113177 : Forces 14 118 13 [1,4,12,0,10,11,3,0,8,0,6,7,2] [] Required := by
  refine priced 10002 [(714,p 0x64b524992838841858841842082102),(715,p 0x5ca524992838841858841842082102),(1428,p 0x2a529244841c2108),(1429,p 0xa5282108)] ?_
  decide +kernel

theorem step183277 : Forces 14 118 17 [1,4,0,12,10,11,3,0,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step183278 : Forces 14 118 17 [1,4,16,12,10,11,3,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step183279 : Forces 14 118 17 [1,4,0,12,10,11,3,16,8,0,6,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step183280 : Forces 14 118 17 [1,4,0,12,10,11,3,0,8,16,6,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step177674 : Forces 14 118 16 [1,4,0,12,10,11,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step183277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183279⟩, True.intro⟩, step183280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168154 : Forces 14 118 15 [1,4,0,12,10,11,3,0,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177674
  decide +kernel

theorem step150424 : Forces 14 118 14 [1,4,0,12,10,11,3,0,8,0,6,7,2] [] Required := by
  refine advance 5 7 ?_ step168154
  decide +kernel

theorem step113178 : Forces 14 118 13 [1,4,0,12,10,11,3,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step150424
  decide +kernel

theorem step113179 : Forces 14 118 13 [1,4,0,0,10,11,3,12,8,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113180 : Forces 14 118 13 [1,4,0,0,10,11,3,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step66590 : Forces 14 118 12 [1,4,0,0,10,11,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step113176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113177⟩, step113178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113179⟩, True.intro⟩, step113180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66591 : Forces 14 118 12 [1,4,0,0,10,0,3,11,8,0,6,7,2] [] Required := by
  refine priced 10003 [(667,p 0x1b354916a40a51c990628f2c518828c2),(1333,p 0xb52878c628b1c318818c2)] ?_
  decide +kernel

theorem step66592 : Forces 14 118 12 [1,4,0,0,10,0,3,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step34984 : Forces 14 118 11 [1,4,0,0,10,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step66587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66588⟩, step66589⟩, True.intro⟩, step66590⟩, True.intro⟩, step66591⟩, True.intro⟩, step66592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34985 : Forces 14 118 11 [1,4,0,0,0,10,3,0,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step34986 : Forces 14 118 11 [1,4,0,0,0,0,3,10,8,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step34987 : Forces 14 118 11 [1,4,0,0,0,0,3,0,8,10,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step18573 : Forces 14 118 10 [1,4,0,0,0,0,3,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step34981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34982⟩, step34983⟩, step34984⟩, step34985⟩, True.intro⟩, step34986⟩, True.intro⟩, step34987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9454 : Forces 14 118 9 [1,4,0,0,0,0,3,0,8,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18573
  decide +kernel

theorem step9455 : Forces 14 118 9 [1,4,0,0,0,0,3,0,0,8,6,7,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step3962 : Forces 14 118 8 [1,4,0,0,0,0,3,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step9448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9449⟩, step9450⟩, step9451⟩, step9452⟩, True.intro⟩, step9453⟩, step9454⟩, step9455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3963 : Forces 14 118 8 [1,4,0,0,0,0,3,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
