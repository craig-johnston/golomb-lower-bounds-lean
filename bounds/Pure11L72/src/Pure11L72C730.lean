import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228985 : CertTree := (.conflictDup 1 4 7 10)
theorem t228985_ok : checkTreeNode 11 72 17 [1,3,16,5,7,8,6,13,9,2] [10] [] t228985 = true := by
  decide +kernel
def t228984 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228984_ok : checkTreeNode 11 72 17 [1,3,0,5,7,8,6,13,9,2] [16,10] [] t228984 = true := by
  decide +kernel
def t226758 : CertTree := (.branch false t228984 [(2,t228985)])
theorem t226758_ok : checkTreeNode 11 72 16 [1,3,0,5,7,8,6,13,9,2] [10] [] t226758 = true := by
  dsimp only [t226758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228984_ok,t228985_ok]
  decide +kernel
def t222402 : CertTree := (.advance 4 6 t226758)
theorem t222402_ok : checkTreeNode 11 72 15 [1,3,0,5,7,8,6,13,9,2] [10] [] t222402 = true := by
  dsimp only [t222402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226758_ok]
  decide +kernel
def t212253 : CertTree := (.conflictDup 5 7 7 10)
theorem t212253_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,6,9,8,2] [11] [] t212253 = true := by
  decide +kernel
def t212252 : CertTree := (.conflictDup 0 3 7 9)
theorem t212252_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,6,9,8,2] [11] [] t212252 = true := by
  decide +kernel
def t212251 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212251_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,6,9,8,2] [13,11] [] t212251 = true := by
  decide +kernel
def t212250 : CertTree := (.conflictDup 3 6 7 9)
theorem t212250_ok : checkTreeNode 11 72 14 [1,3,0,5,7,9,6,13,8,2] [11] [] t212250 = true := by
  decide +kernel
def t212249 : CertTree := (.conflictDup 0 4 4 7)
theorem t212249_ok : checkTreeNode 11 72 14 [1,3,13,5,7,9,6,0,8,2] [11] [] t212249 = true := by
  decide +kernel
def t212248 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212248_ok : checkTreeNode 11 72 14 [1,3,0,5,7,9,6,0,8,2] [13,11] [] t212248 = true := by
  decide +kernel
def t212247 : CertTree := (.conflictDup 5 7 7 10)
theorem t212247_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,6,8,9,2] [10] [] t212247 = true := by
  decide +kernel
def t212246 : CertTree := (.conflictDup 0 3 7 9)
theorem t212246_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,6,8,9,2] [10] [] t212246 = true := by
  decide +kernel
def t212245 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212245_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,6,8,9,2] [13,10] [] t212245 = true := by
  decide +kernel
def t212244 : CertTree := (.advance 5 7 t222402)
theorem t212244_ok : checkTreeNode 11 72 14 [1,3,0,5,7,8,6,13,9,2] [10] [] t212244 = true := by
  dsimp only [t212244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222402_ok]
  decide +kernel
def t212243 : CertTree := (.conflictDup 1 4 4 7)
theorem t212243_ok : checkTreeNode 11 72 14 [1,3,13,5,7,8,6,0,9,2] [10] [] t212243 = true := by
  decide +kernel
def t212242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212242_ok : checkTreeNode 11 72 14 [1,3,0,5,7,8,6,0,9,2] [13,10] [] t212242 = true := by
  decide +kernel
def t192379 : CertTree := (.conflictDup 3 5 7 9)
theorem t192379_ok : checkTreeNode 11 72 13 [1,3,0,5,12,8,6,10,7,2] [11] [] t192379 = true := by
  decide +kernel
def t192378 : CertTree := (.conflictDup 2 4 7 9)
theorem t192378_ok : checkTreeNode 11 72 13 [1,3,12,5,0,8,6,10,7,2] [11] [] t192378 = true := by
  decide +kernel
def t192377 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192377_ok : checkTreeNode 11 72 13 [1,3,0,5,0,8,6,10,7,2] [12,11] [] t192377 = true := by
  decide +kernel
def t192376 : CertTree := (.conflictDup 4 6 6 8)
theorem t192376_ok : checkTreeNode 11 72 13 [1,3,0,5,10,8,6,12,7,2] [11] [] t192376 = true := by
  decide +kernel
def t192375 : CertTree := (.conflictDup 1 3 3 5)
theorem t192375_ok : checkTreeNode 11 72 13 [1,3,12,5,10,8,6,0,7,2] [11] [] t192375 = true := by
  decide +kernel
def t192374 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192374_ok : checkTreeNode 11 72 13 [1,3,0,5,10,8,6,0,7,2] [12,11] [] t192374 = true := by
  decide +kernel
def t192373 : CertTree := (.conflictDup 4 6 7 10)
theorem t192373_ok : checkTreeNode 11 72 13 [1,3,0,5,12,8,6,11,7,2] [10] [] t192373 = true := by
  decide +kernel
def t192372 : CertTree := (.conflictDup 1 4 7 10)
theorem t192372_ok : checkTreeNode 11 72 13 [1,3,12,5,0,8,6,11,7,2] [10] [] t192372 = true := by
  decide +kernel
def t192371 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192371_ok : checkTreeNode 11 72 13 [1,3,0,5,0,8,6,11,7,2] [12,10] [] t192371 = true := by
  decide +kernel
def t192370 : CertTree := (.conflictDup 4 6 7 9)
theorem t192370_ok : checkTreeNode 11 72 13 [1,3,0,5,11,8,6,12,7,2] [10] [] t192370 = true := by
  decide +kernel
def t192369 : CertTree := (.conflictDup 0 3 3 5)
theorem t192369_ok : checkTreeNode 11 72 13 [1,3,12,5,11,8,6,0,7,2] [10] [] t192369 = true := by
  decide +kernel
def t192368 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192368_ok : checkTreeNode 11 72 13 [1,3,0,5,11,8,6,0,7,2] [12,10] [] t192368 = true := by
  decide +kernel
def t192367 : CertTree := (.conflictDup 3 6 6 10)
theorem t192367_ok : checkTreeNode 11 72 13 [1,3,0,5,8,12,6,10,7,2] [11] [] t192367 = true := by
  decide +kernel
def t192366 : CertTree := (.conflictDup 2 4 7 9)
theorem t192366_ok : checkTreeNode 11 72 13 [1,3,12,5,8,0,6,10,7,2] [11] [] t192366 = true := by
  decide +kernel
def t192365 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192365_ok : checkTreeNode 11 72 13 [1,3,0,5,8,0,6,10,7,2] [12,11] [] t192365 = true := by
  decide +kernel
def t192364 : CertTree := (.conflictDup 4 6 6 8)
theorem t192364_ok : checkTreeNode 11 72 13 [1,3,0,5,8,10,6,12,7,2] [11] [] t192364 = true := by
  decide +kernel
def t192363 : CertTree := (.conflictDup 0 3 5 7)
theorem t192363_ok : checkTreeNode 11 72 13 [1,3,12,5,8,10,6,0,7,2] [11] [] t192363 = true := by
  decide +kernel
def t192362 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192362_ok : checkTreeNode 11 72 13 [1,3,0,5,8,10,6,0,7,2] [12,11] [] t192362 = true := by
  decide +kernel
def t192361 : CertTree := (.conflictDup 4 6 7 10)
theorem t192361_ok : checkTreeNode 11 72 13 [1,3,0,5,8,12,6,11,7,2] [10] [] t192361 = true := by
  decide +kernel
def t192360 : CertTree := (.conflictDup 1 4 7 10)
theorem t192360_ok : checkTreeNode 11 72 13 [1,3,12,5,8,0,6,11,7,2] [10] [] t192360 = true := by
  decide +kernel
def t192359 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192359_ok : checkTreeNode 11 72 13 [1,3,0,5,8,0,6,11,7,2] [12,10] [] t192359 = true := by
  decide +kernel
def t192358 : CertTree := (.conflictDup 4 6 7 9)
theorem t192358_ok : checkTreeNode 11 72 13 [1,3,0,5,8,11,6,12,7,2] [10] [] t192358 = true := by
  decide +kernel
def t192357 : CertTree := (.conflictDup 2 4 5 7)
theorem t192357_ok : checkTreeNode 11 72 13 [1,3,12,5,8,11,6,0,7,2] [10] [] t192357 = true := by
  decide +kernel
def t192356 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192356_ok : checkTreeNode 11 72 13 [1,3,0,5,8,11,6,0,7,2] [12,10] [] t192356 = true := by
  decide +kernel
def t192355 : CertTree := (.conflictDup 4 6 7 10)
theorem t192355_ok : checkTreeNode 11 72 13 [1,3,0,5,10,11,6,12,7,2] [8] [] t192355 = true := by
  decide +kernel
def t192354 : CertTree := (.conflictDup 2 4 5 7)
theorem t192354_ok : checkTreeNode 11 72 13 [1,3,12,5,10,11,6,0,7,2] [8] [] t192354 = true := by
  decide +kernel
def t192353 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192353_ok : checkTreeNode 11 72 13 [1,3,0,5,10,11,6,0,7,2] [12,8] [] t192353 = true := by
  decide +kernel
def t192352 : CertTree := (.conflictDup 4 6 6 9)
theorem t192352_ok : checkTreeNode 11 72 13 [1,3,0,5,9,12,6,7,8,2] [11] [] t192352 = true := by
  decide +kernel
def t192351 : CertTree := (.conflictDup 2 4 7 10)
theorem t192351_ok : checkTreeNode 11 72 13 [1,3,12,5,9,0,6,7,8,2] [11] [] t192351 = true := by
  decide +kernel
def t192350 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192350_ok : checkTreeNode 11 72 13 [1,3,0,5,9,0,6,7,8,2] [12,11] [] t192350 = true := by
  decide +kernel
def t192349 : CertTree := (.conflictDup 4 7 7 10)
theorem t192349_ok : checkTreeNode 11 72 13 [1,3,0,5,9,7,6,12,8,2] [11] [] t192349 = true := by
  decide +kernel
def t192348 : CertTree := (.conflictDup 0 3 4 6)
theorem t192348_ok : checkTreeNode 11 72 13 [1,3,12,5,9,7,6,0,8,2] [11] [] t192348 = true := by
  decide +kernel
def t192347 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192347_ok : checkTreeNode 11 72 13 [1,3,0,5,9,7,6,0,8,2] [12,11] [] t192347 = true := by
  decide +kernel
def t192346 : CertTree := (.conflictDup 4 6 6 8)
theorem t192346_ok : checkTreeNode 11 72 13 [1,3,0,5,11,7,6,12,8,2] [9] [] t192346 = true := by
  decide +kernel
def t192345 : CertTree := (.conflictDup 0 3 3 5)
theorem t192345_ok : checkTreeNode 11 72 13 [1,3,12,5,11,7,6,0,8,2] [9] [] t192345 = true := by
  decide +kernel
def t192344 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192344_ok : checkTreeNode 11 72 13 [1,3,0,5,11,7,6,0,8,2] [12,9] [] t192344 = true := by
  decide +kernel
def t192343 : CertTree := (.branch false t212251 [(2,t212252),(5,t212253)])
theorem t192343_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,6,9,8,2] [11] [] t192343 = true := by
  dsimp only [t192343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212251_ok,t212252_ok,t212253_ok]
  decide +kernel
def t192342 : CertTree := (.branch false t212248 [(2,t212249),(7,t212250)])
theorem t192342_ok : checkTreeNode 11 72 13 [1,3,0,5,7,9,6,0,8,2] [11] [] t192342 = true := by
  dsimp only [t192342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212248_ok,t212249_ok,t212250_ok]
  decide +kernel
def t192341 : CertTree := (.branch false t212245 [(2,t212246),(5,t212247)])
theorem t192341_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,6,8,9,2] [10] [] t192341 = true := by
  dsimp only [t192341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212245_ok,t212246_ok,t212247_ok]
  decide +kernel
def t192340 : CertTree := (.branch false t212242 [(2,t212243),(7,t212244)])
theorem t192340_ok : checkTreeNode 11 72 13 [1,3,0,5,7,8,6,0,9,2] [10] [] t192340 = true := by
  dsimp only [t192340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212242_ok,t212243_ok,t212244_ok]
  decide +kernel
def t163117 : CertTree := (.conflictDup 4 6 6 9)
theorem t163117_ok : checkTreeNode 11 72 12 [1,3,0,5,11,10,6,8,7,2] [] [] t163117 = true := by
  decide +kernel
def t163116 : CertTree := (.conflictDup 0 3 7 9)
theorem t163116_ok : checkTreeNode 11 72 12 [1,3,11,5,0,10,6,8,7,2] [] [] t163116 = true := by
  decide +kernel
def t163115 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163115_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,6,8,7,2] [11] [] t163115 = true := by
  decide +kernel
def t163114 : CertTree := (.conflictDup 4 6 7 10)
theorem t163114_ok : checkTreeNode 11 72 12 [1,3,0,5,11,8,6,10,7,2] [] [] t163114 = true := by
  decide +kernel
def t163113 : CertTree := (.conflictDup 1 4 7 10)
theorem t163113_ok : checkTreeNode 11 72 12 [1,3,11,5,0,8,6,10,7,2] [] [] t163113 = true := by
  decide +kernel
def t163112 : CertTree := (.branch false t192377 [(2,t192378),(4,t192379)])
theorem t163112_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,6,10,7,2] [11] [] t163112 = true := by
  dsimp only [t163112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192377_ok,t192378_ok,t192379_ok]
  decide +kernel
def t163111 : CertTree := (.conflictDup 4 6 7 9)
theorem t163111_ok : checkTreeNode 11 72 12 [1,3,0,5,10,8,6,11,7,2] [] [] t163111 = true := by
  decide +kernel
def t163110 : CertTree := (.conflictDup 1 3 5 7)
theorem t163110_ok : checkTreeNode 11 72 12 [1,3,11,5,10,8,6,0,7,2] [] [] t163110 = true := by
  decide +kernel
def t163109 : CertTree := (.branch false t192374 [(2,t192375),(7,t192376)])
theorem t163109_ok : checkTreeNode 11 72 12 [1,3,0,5,10,8,6,0,7,2] [11] [] t163109 = true := by
  dsimp only [t163109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192374_ok,t192375_ok,t192376_ok]
  decide +kernel
def t163108 : CertTree := (.branch false t192371 [(2,t192372),(4,t192373)])
theorem t163108_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,6,11,7,2] [10] [] t163108 = true := by
  dsimp only [t163108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192371_ok,t192372_ok,t192373_ok]
  decide +kernel
def t163107 : CertTree := (.branch false t192368 [(2,t192369),(7,t192370)])
theorem t163107_ok : checkTreeNode 11 72 12 [1,3,0,5,11,8,6,0,7,2] [10] [] t163107 = true := by
  dsimp only [t163107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192368_ok,t192369_ok,t192370_ok]
  decide +kernel
def t163106 : CertTree := (.conflictDup 1 3 5 7)
theorem t163106_ok : checkTreeNode 11 72 12 [1,3,11,5,0,8,6,0,7,2] [10] [] t163106 = true := by
  decide +kernel
def t163105 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163105_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,6,0,7,2] [11,10] [] t163105 = true := by
  decide +kernel
def t163104 : CertTree := (.conflictDup 4 6 7 10)
theorem t163104_ok : checkTreeNode 11 72 12 [1,3,0,5,8,11,6,10,7,2] [] [] t163104 = true := by
  decide +kernel
def t163103 : CertTree := (.conflictDup 1 4 7 10)
theorem t163103_ok : checkTreeNode 11 72 12 [1,3,11,5,8,0,6,10,7,2] [] [] t163103 = true := by
  decide +kernel
def t163102 : CertTree := (.branch false t192365 [(2,t192366),(5,t192367)])
theorem t163102_ok : checkTreeNode 11 72 12 [1,3,0,5,8,0,6,10,7,2] [11] [] t163102 = true := by
  dsimp only [t163102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192365_ok,t192366_ok,t192367_ok]
  decide +kernel
def t163101 : CertTree := (.conflictDup 4 6 7 9)
theorem t163101_ok : checkTreeNode 11 72 12 [1,3,0,5,8,10,6,11,7,2] [] [] t163101 = true := by
  decide +kernel
def t163100 : CertTree := (.conflictDup 2 4 5 7)
theorem t163100_ok : checkTreeNode 11 72 12 [1,3,11,5,8,10,6,0,7,2] [] [] t163100 = true := by
  decide +kernel
def t163099 : CertTree := (.branch false t192362 [(2,t192363),(7,t192364)])
theorem t163099_ok : checkTreeNode 11 72 12 [1,3,0,5,8,10,6,0,7,2] [11] [] t163099 = true := by
  dsimp only [t163099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192362_ok,t192363_ok,t192364_ok]
  decide +kernel
def t163098 : CertTree := (.branch false t192359 [(2,t192360),(5,t192361)])
theorem t163098_ok : checkTreeNode 11 72 12 [1,3,0,5,8,0,6,11,7,2] [10] [] t163098 = true := by
  dsimp only [t163098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192359_ok,t192360_ok,t192361_ok]
  decide +kernel
def t163097 : CertTree := (.branch false t192356 [(2,t192357),(7,t192358)])
theorem t163097_ok : checkTreeNode 11 72 12 [1,3,0,5,8,11,6,0,7,2] [10] [] t163097 = true := by
  dsimp only [t163097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192356_ok,t192357_ok,t192358_ok]
  decide +kernel
def t163096 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163096_ok : checkTreeNode 11 72 12 [1,3,11,5,8,0,6,0,7,2] [10] [] t163096 = true := by
  decide +kernel
def t163095 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163095_ok : checkTreeNode 11 72 12 [1,3,0,5,8,0,6,0,7,2] [11,10] [] t163095 = true := by
  decide +kernel
def t163094 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163094_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,6,11,7,2] [8] [] t163094 = true := by
  decide +kernel
def t163093 : CertTree := (.conflictDup 3 5 5 7)
theorem t163093_ok : checkTreeNode 11 72 12 [1,3,0,5,11,10,6,0,7,2] [8] [] t163093 = true := by
  decide +kernel
def t163092 : CertTree := (.conflictDup 2 4 5 7)
theorem t163092_ok : checkTreeNode 11 72 12 [1,3,11,5,0,10,6,0,7,2] [8] [] t163092 = true := by
  decide +kernel
def t163091 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163091_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,6,0,7,2] [11,8] [] t163091 = true := by
  decide +kernel
def t163090 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t163090_ok : checkTreeNode 11 72 12 [1,3,0,5,10,0,6,11,7,2] [8] [] t163090 = true := by
  decide +kernel
def t163089 : CertTree := (.branch false t192353 [(2,t192354),(7,t192355)])
theorem t163089_ok : checkTreeNode 11 72 12 [1,3,0,5,10,11,6,0,7,2] [8] [] t163089 = true := by
  dsimp only [t163089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192353_ok,t192354_ok,t192355_ok]
  decide +kernel
def t163088 : CertTree := (.conflictDup 0 3 3 5)
theorem t163088_ok : checkTreeNode 11 72 12 [1,3,11,5,10,0,6,0,7,2] [8] [] t163088 = true := by
  decide +kernel
def t163087 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163087_ok : checkTreeNode 11 72 12 [1,3,0,5,10,0,6,0,7,2] [11,8] [] t163087 = true := by
  decide +kernel
def t163086 : CertTree := (.conflictDup 5 7 7 10)
theorem t163086_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,6,7,8,2] [] [] t163086 = true := by
  decide +kernel
def t163085 : CertTree := (.conflictDup 0 3 7 9)
theorem t163085_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,6,7,8,2] [] [] t163085 = true := by
  decide +kernel
def t163084 : CertTree := (.branch false t192350 [(2,t192351),(5,t192352)])
theorem t163084_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,6,7,8,2] [11] [] t163084 = true := by
  dsimp only [t163084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192350_ok,t192351_ok,t192352_ok]
  decide +kernel
def t163083 : CertTree := (.conflictDup 3 6 6 9)
theorem t163083_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,6,9,8,2] [] [] t163083 = true := by
  decide +kernel
def t163082 : CertTree := (.conflictDup 1 4 7 10)
theorem t163082_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,6,9,8,2] [] [] t163082 = true := by
  decide +kernel
def t163081 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t163081_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,6,9,8,2] [11] [] t163081 = true := by
  decide +kernel
def t163080 : CertTree := (.conflictDup 3 6 7 10)
theorem t163080_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,6,11,8,2] [] [] t163080 = true := by
  decide +kernel
def t163079 : CertTree := (.conflictDup 2 4 4 6)
theorem t163079_ok : checkTreeNode 11 72 12 [1,3,11,5,9,7,6,0,8,2] [] [] t163079 = true := by
  decide +kernel
def t163078 : CertTree := (.branch false t192347 [(2,t192348),(7,t192349)])
theorem t163078_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,6,0,8,2] [11] [] t163078 = true := by
  dsimp only [t163078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192347_ok,t192348_ok,t192349_ok]
  decide +kernel
def t163077 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t163077_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,6,11,8,2] [9] [] t163077 = true := by
  decide +kernel
def t163076 : CertTree := (.branch false t192344 [(2,t192345),(7,t192346)])
theorem t163076_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,6,0,8,2] [9] [] t163076 = true := by
  dsimp only [t163076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192344_ok,t192345_ok,t192346_ok]
  decide +kernel
def t163075 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163075_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,6,0,8,2] [9] [] t163075 = true := by
  decide +kernel
def t163074 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163074_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,6,0,8,2] [11,9] [] t163074 = true := by
  decide +kernel
def t163073 : CertTree := (.conflictDup 5 7 7 9)
theorem t163073_ok : checkTreeNode 11 72 12 [1,3,0,5,7,11,6,9,8,2] [] [] t163073 = true := by
  decide +kernel
def t163072 : CertTree := (.conflictDup 1 4 7 10)
theorem t163072_ok : checkTreeNode 11 72 12 [1,3,11,5,7,0,6,9,8,2] [] [] t163072 = true := by
  decide +kernel
def t163071 : CertTree := (.advance 3 5 t192343)
theorem t163071_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,6,9,8,2] [11] [] t163071 = true := by
  dsimp only [t163071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192343_ok]
  decide +kernel
def t163070 : CertTree := (.conflictDup 3 6 7 10)
theorem t163070_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,6,11,8,2] [] [] t163070 = true := by
  decide +kernel
def t163069 : CertTree := (.conflictDup 0 3 5 7)
theorem t163069_ok : checkTreeNode 11 72 12 [1,3,11,5,7,9,6,0,8,2] [] [] t163069 = true := by
  decide +kernel
def t163068 : CertTree := (.advance 3 5 t192342)
theorem t163068_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,6,0,8,2] [11] [] t163068 = true := by
  dsimp only [t163068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192342_ok]
  decide +kernel
def t163067 : CertTree := (.advance 3 5 t192341)
theorem t163067_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,6,8,9,2] [10] [] t163067 = true := by
  dsimp only [t163067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192341_ok]
  decide +kernel
def t163066 : CertTree := (.advance 3 5 t192340)
theorem t163066_ok : checkTreeNode 11 72 12 [1,3,0,5,7,8,6,0,9,2] [10] [] t163066 = true := by
  dsimp only [t163066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192340_ok]
  decide +kernel
def t126547 : CertTree := (.branch false t163115 [(2,t163116),(4,t163117)])
theorem t126547_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,6,8,7,2] [] [] t126547 = true := by
  dsimp only [t126547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163115_ok,t163116_ok,t163117_ok]
  decide +kernel
def t126546 : CertTree := (.conflictDup 3 5 7 9)
theorem t126546_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,6,8,7,2] [] [] t126546 = true := by
  decide +kernel
def t126545 : CertTree := (.conflictDup 2 4 7 9)
theorem t126545_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,6,8,7,2] [] [] t126545 = true := by
  decide +kernel
def t126544 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t126544_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,6,8,7,2] [10] [] t126544 = true := by
  decide +kernel
def t126543 : CertTree := (.branch false t163112 [(2,t163113),(4,t163114)])
theorem t126543_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,6,10,7,2] [] [] t126543 = true := by
  dsimp only [t126543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163112_ok,t163113_ok,t163114_ok]
  decide +kernel
def t126542 : CertTree := (.branch false t163109 [(2,t163110),(7,t163111)])
theorem t126542_ok : checkTreeNode 11 72 11 [1,3,0,5,10,8,6,0,7,2] [] [] t126542 = true := by
  dsimp only [t126542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163109_ok,t163110_ok,t163111_ok]
  decide +kernel
def t126541 : CertTree := (.conflictDup 0 3 5 7)
theorem t126541_ok : checkTreeNode 11 72 11 [1,3,10,5,0,8,6,0,7,2] [] [] t126541 = true := by
  decide +kernel
def t126540 : CertTree := (.branch false t163105 [(2,t163106),(4,t163107),(7,t163108)])
theorem t126540_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,6,0,7,2] [10] [] t126540 = true := by
  dsimp only [t126540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163105_ok,t163106_ok,t163107_ok,t163108_ok]
  decide +kernel
def t126539 : CertTree := (.branch false t163102 [(2,t163103),(5,t163104)])
theorem t126539_ok : checkTreeNode 11 72 11 [1,3,0,5,8,0,6,10,7,2] [] [] t126539 = true := by
  dsimp only [t126539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163102_ok,t163103_ok,t163104_ok]
  decide +kernel
def t126538 : CertTree := (.branch false t163099 [(2,t163100),(7,t163101)])
theorem t126538_ok : checkTreeNode 11 72 11 [1,3,0,5,8,10,6,0,7,2] [] [] t126538 = true := by
  dsimp only [t126538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163099_ok,t163100_ok,t163101_ok]
  decide +kernel
def t126537 : CertTree := (.conflictDup 1 3 3 5)
theorem t126537_ok : checkTreeNode 11 72 11 [1,3,10,5,8,0,6,0,7,2] [] [] t126537 = true := by
  decide +kernel
def t126536 : CertTree := (.branch false t163095 [(2,t163096),(5,t163097),(7,t163098)])
theorem t126536_ok : checkTreeNode 11 72 11 [1,3,0,5,8,0,6,0,7,2] [10] [] t126536 = true := by
  dsimp only [t126536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163095_ok,t163096_ok,t163097_ok,t163098_ok]
  decide +kernel
def t126535 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t126535_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,6,10,7,2] [8] [] t126535 = true := by
  decide +kernel
def t126534 : CertTree := (.branch false t163091 [(2,t163092),(4,t163093),(7,t163094)])
theorem t126534_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,6,0,7,2] [8] [] t126534 = true := by
  dsimp only [t126534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163091_ok,t163092_ok,t163093_ok,t163094_ok]
  decide +kernel
def t126533 : CertTree := (.branch false t163087 [(2,t163088),(5,t163089),(7,t163090)])
theorem t126533_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,6,0,7,2] [8] [] t126533 = true := by
  dsimp only [t126533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163087_ok,t163088_ok,t163089_ok,t163090_ok]
  decide +kernel
def t126532 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t126532_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,6,0,7,2] [8] [] t126532 = true := by
  decide +kernel
def t126531 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t126531_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,6,0,7,2] [10,8] [] t126531 = true := by
  decide +kernel
def t126530 : CertTree := (.branch false t163084 [(2,t163085),(5,t163086)])
theorem t126530_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,6,7,8,2] [] [] t126530 = true := by
  dsimp only [t126530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163084_ok,t163085_ok,t163086_ok]
  decide +kernel
def t126529 : CertTree := (.conflictDup 4 6 7 10)
theorem t126529_ok : checkTreeNode 11 72 11 [1,3,0,5,10,8,6,7,9,2] [] [] t126529 = true := by
  decide +kernel
def t126528 : CertTree := (.conflictDup 1 4 7 10)
theorem t126528_ok : checkTreeNode 11 72 11 [1,3,10,5,0,8,6,7,9,2] [] [] t126528 = true := by
  decide +kernel
def t126527 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t126527_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,6,7,9,2] [10] [] t126527 = true := by
  decide +kernel
def t126526 : CertTree := (.branch false t163081 [(2,t163082),(4,t163083)])
theorem t126526_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,6,9,8,2] [] [] t126526 = true := by
  dsimp only [t126526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163081_ok,t163082_ok,t163083_ok]
  decide +kernel
def t126525 : CertTree := (.branch false t163078 [(2,t163079),(7,t163080)])
theorem t126525_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,6,0,8,2] [] [] t126525 = true := by
  dsimp only [t126525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163078_ok,t163079_ok,t163080_ok]
  decide +kernel
def t126524 : CertTree := (.branch false t163074 [(2,t163075),(4,t163076),(7,t163077)])
theorem t126524_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,6,0,8,2] [9] [] t126524 = true := by
  dsimp only [t126524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163074_ok,t163075_ok,t163076_ok,t163077_ok]
  decide +kernel
def t126523 : CertTree := (.conflictDup 4 6 7 9)
theorem t126523_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,6,8,9,2] [] [] t126523 = true := by
  decide +kernel
def t126522 : CertTree := (.conflictDup 0 4 7 10)
theorem t126522_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,6,8,9,2] [] [] t126522 = true := by
  decide +kernel
def t126521 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t126521_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,6,8,9,2] [10] [] t126521 = true := by
  decide +kernel
def t126520 : CertTree := (.branch false t163071 [(2,t163072),(5,t163073)])
theorem t126520_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,6,9,8,2] [] [] t126520 = true := by
  dsimp only [t126520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163071_ok,t163072_ok,t163073_ok]
  decide +kernel
def t126519 : CertTree := (.branch false t163068 [(2,t163069),(7,t163070)])
theorem t126519_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,6,0,8,2] [] [] t126519 = true := by
  dsimp only [t126519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163068_ok,t163069_ok,t163070_ok]
  decide +kernel
def t126518 : CertTree := (.conflictDup 4 6 7 9)
theorem t126518_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,6,8,9,2] [] [] t126518 = true := by
  decide +kernel
def t126517 : CertTree := (.conflictDup 0 4 7 10)
theorem t126517_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,6,8,9,2] [] [] t126517 = true := by
  decide +kernel
def t126516 : CertTree := (.advance 8 10 t163067)
theorem t126516_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,6,8,9,2] [10] [] t126516 = true := by
  dsimp only [t126516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163067_ok]
  decide +kernel
def t126515 : CertTree := (.conflictDup 3 5 8 10)
theorem t126515_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,6,8,10,2] [] [] t126515 = true := by
  decide +kernel
def t126514 : CertTree := (.conflictDup 0 3 6 8)
theorem t126514_ok : checkTreeNode 11 72 11 [1,3,10,5,7,9,6,8,0,2] [] [] t126514 = true := by
  decide +kernel
def t126513 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t126513_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,6,8,0,2] [10] [] t126513 = true := by
  decide +kernel
def t126512 : CertTree := (.conflictDup 4 7 7 10)
theorem t126512_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,6,10,9,2] [] [] t126512 = true := by
  decide +kernel
def t126511 : CertTree := (.conflictDup 0 3 5 7)
theorem t126511_ok : checkTreeNode 11 72 11 [1,3,10,5,7,8,6,0,9,2] [] [] t126511 = true := by
  decide +kernel
def t126510 : CertTree := (.advance 8 10 t163066)
theorem t126510_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,6,0,9,2] [10] [] t126510 = true := by
  dsimp only [t126510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163066_ok]
  decide +kernel
def t87390 : CertTree := (.branch false t126544 [(2,t126545),(4,t126546),(5,t126547)])
theorem t87390_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,6,8,7,2] [] [] t87390 = true := by
  dsimp only [t87390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126544_ok,t126545_ok,t126546_ok,t126547_ok]
  decide +kernel
def t87389 : CertTree := (.branch false t126540 [(2,t126541),(4,t126542),(7,t126543)])
theorem t87389_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,6,0,7,2] [] [] t87389 = true := by
  dsimp only [t87389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126540_ok,t126541_ok,t126542_ok,t126543_ok]
  decide +kernel
def t87388 : CertTree := (.branch false t126536 [(2,t126537),(5,t126538),(7,t126539)])
theorem t87388_ok : checkTreeNode 11 72 10 [1,3,0,5,8,0,6,0,7,2] [] [] t87388 = true := by
  dsimp only [t87388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126536_ok,t126537_ok,t126538_ok,t126539_ok]
  decide +kernel
def t87387 : CertTree := (.branch false t126531 [(2,t126532),(4,t126533),(5,t126534),(7,t126535)])
theorem t87387_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,6,0,7,2] [8] [] t87387 = true := by
  dsimp only [t87387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126531_ok,t126532_ok,t126533_ok,t126534_ok,t126535_ok]
  decide +kernel
def t87386 : CertTree := (.conflictDup 5 7 7 9)
theorem t87386_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,6,7,8,2] [] [] t87386 = true := by
  decide +kernel
def t87385 : CertTree := (.advance 8 10 t126530)
theorem t87385_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,6,7,8,2] [] [] t87385 = true := by
  dsimp only [t87385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126530_ok]
  decide +kernel
def t87384 : CertTree := (.conflictDup 1 4 7 10)
theorem t87384_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,6,7,8,2] [] [] t87384 = true := by
  decide +kernel
def t87383 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t87383_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,6,7,8,2] [9] [] t87383 = true := by
  decide +kernel
def t87382 : CertTree := (.branch false t126527 [(2,t126528),(4,t126529)])
theorem t87382_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,6,7,9,2] [] [] t87382 = true := by
  dsimp only [t87382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126527_ok,t126528_ok,t126529_ok]
  decide +kernel
def t87381 : CertTree := (.conflictDup 3 5 5 7)
theorem t87381_ok : checkTreeNode 11 72 10 [1,3,0,5,9,8,6,7,0,2] [] [] t87381 = true := by
  decide +kernel
def t87380 : CertTree := (.conflictDup 0 3 6 8)
theorem t87380_ok : checkTreeNode 11 72 10 [1,3,9,5,0,8,6,7,0,2] [] [] t87380 = true := by
  decide +kernel
def t87379 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t87379_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,6,7,0,2] [9] [] t87379 = true := by
  decide +kernel
def t87378 : CertTree := (.advance 8 10 t126526)
theorem t87378_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,6,9,8,2] [] [] t87378 = true := by
  dsimp only [t87378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126526_ok]
  decide +kernel
def t87377 : CertTree := (.advance 8 10 t126525)
theorem t87377_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,6,0,8,2] [] [] t87377 = true := by
  dsimp only [t87377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126525_ok]
  decide +kernel
def t87376 : CertTree := (.conflictDup 0 3 5 7)
theorem t87376_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,6,0,8,2] [] [] t87376 = true := by
  decide +kernel
def t87375 : CertTree := (.advance 8 10 t126524)
theorem t87375_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,6,0,8,2] [9] [] t87375 = true := by
  dsimp only [t87375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126524_ok]
  decide +kernel
def t87374 : CertTree := (.branch false t126521 [(2,t126522),(4,t126523)])
theorem t87374_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,6,8,9,2] [] [] t87374 = true := by
  dsimp only [t87374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126521_ok,t126522_ok,t126523_ok]
  decide +kernel
def t87373 : CertTree := (.conflictDup 3 5 6 8)
theorem t87373_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,6,8,0,2] [] [] t87373 = true := by
  decide +kernel
def t87372 : CertTree := (.conflictDup 2 4 6 8)
theorem t87372_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,6,8,0,2] [] [] t87372 = true := by
  decide +kernel
def t87371 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t87371_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,6,8,0,2] [9] [] t87371 = true := by
  decide +kernel
def t87370 : CertTree := (.advance 8 10 t126520)
theorem t87370_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,6,9,8,2] [] [] t87370 = true := by
  dsimp only [t87370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126520_ok]
  decide +kernel
def t87369 : CertTree := (.advance 8 10 t126519)
theorem t87369_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,6,0,8,2] [] [] t87369 = true := by
  dsimp only [t87369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126519_ok]
  decide +kernel
def t87368 : CertTree := (.conflictDup 1 3 3 5)
theorem t87368_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,6,0,8,2] [] [] t87368 = true := by
  decide +kernel
def t87367 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t87367_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,6,0,8,2] [9] [] t87367 = true := by
  decide +kernel
def t87366 : CertTree := (.branch false t126516 [(2,t126517),(5,t126518)])
theorem t87366_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,6,8,9,2] [] [] t87366 = true := by
  dsimp only [t87366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126516_ok,t126517_ok,t126518_ok]
  decide +kernel
def t87365 : CertTree := (.branch false t126513 [(2,t126514),(8,t126515)])
theorem t87365_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,6,8,0,2] [] [] t87365 = true := by
  dsimp only [t87365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126513_ok,t126514_ok,t126515_ok]
  decide +kernel
def t87364 : CertTree := (.conflictDup 2 4 6 8)
theorem t87364_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,6,8,0,2] [] [] t87364 = true := by
  decide +kernel
def t87363 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87363_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,6,8,0,2] [9] [] t87363 = true := by
  decide +kernel
def t87362 : CertTree := (.branch false t126510 [(2,t126511),(7,t126512)])
theorem t87362_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,6,0,9,2] [] [] t87362 = true := by
  dsimp only [t87362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126510_ok,t126511_ok,t126512_ok]
  decide +kernel
def t87361 : CertTree := (.conflictDup 4 6 6 8)
theorem t87361_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,6,9,0,2] [] [] t87361 = true := by
  decide +kernel
def t87360 : CertTree := (.conflictDup 2 4 5 7)
theorem t87360_ok : checkTreeNode 11 72 10 [1,3,9,5,7,8,6,0,0,2] [] [] t87360 = true := by
  decide +kernel
def t87359 : CertTree := (.dual 7 [(1,p 0x1554a41c420c2c418820c2)] [])
theorem t87359_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,6,0,0,2] [9] [] t87359 = true := by
  decide +kernel
def t52461 : CertTree := (.advance 8 10 t87390)
theorem t52461_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,8,7,2] [] [] t52461 = true := by
  dsimp only [t52461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87390_ok]
  decide +kernel
def t52460 : CertTree := (.advance 8 10 t87389)
theorem t52460_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,6,0,7,2] [] [] t52460 = true := by
  dsimp only [t52460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87389_ok]
  decide +kernel
def t52459 : CertTree := (.advance 8 10 t87388)
theorem t52459_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,6,0,7,2] [] [] t52459 = true := by
  dsimp only [t52459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87388_ok]
  decide +kernel
def t52458 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t52458_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,6,0,7,2] [] [] t52458 = true := by
  decide +kernel
def t52457 : CertTree := (.advance 8 10 t87387)
theorem t52457_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,0,7,2] [8] [] t52457 = true := by
  dsimp only [t52457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87387_ok]
  decide +kernel
def t52456 : CertTree := (.branch false t87383 [(2,t87384),(4,t87385),(5,t87386)])
theorem t52456_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,7,8,2] [] [] t52456 = true := by
  dsimp only [t52456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87383_ok,t87384_ok,t87385_ok,t87386_ok]
  decide +kernel
def t52455 : CertTree := (.branch false t87379 [(2,t87380),(4,t87381),(8,t87382)])
theorem t52455_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,6,7,0,2] [] [] t52455 = true := by
  dsimp only [t52455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87379_ok,t87380_ok,t87381_ok,t87382_ok]
  decide +kernel
def t52454 : CertTree := (.conflictDup 3 5 6 8)
theorem t52454_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,6,7,0,2] [] [] t52454 = true := by
  decide +kernel
def t52453 : CertTree := (.conflictDup 2 4 6 8)
theorem t52453_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,6,7,0,2] [] [] t52453 = true := by
  decide +kernel
def t52452 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t52452_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,7,0,2] [8] [] t52452 = true := by
  decide +kernel
def t52451 : CertTree := (.branch false t87375 [(2,t87376),(4,t87377),(7,t87378)])
theorem t52451_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,6,0,8,2] [] [] t52451 = true := by
  dsimp only [t52451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87375_ok,t87376_ok,t87377_ok,t87378_ok]
  decide +kernel
def t52450 : CertTree := (.branch false t87371 [(2,t87372),(4,t87373),(8,t87374)])
theorem t52450_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,6,8,0,2] [] [] t52450 = true := by
  dsimp only [t52450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87371_ok,t87372_ok,t87373_ok,t87374_ok]
  decide +kernel
def t52449 : CertTree := (.conflictDup 3 5 5 7)
theorem t52449_ok : checkTreeNode 11 72 9 [1,3,0,5,8,7,6,0,0,2] [] [] t52449 = true := by
  decide +kernel
def t52448 : CertTree := (.conflictDup 2 4 5 7)
theorem t52448_ok : checkTreeNode 11 72 9 [1,3,8,5,0,7,6,0,0,2] [] [] t52448 = true := by
  decide +kernel
def t52447 : CertTree := (.dual 7 [(1,p 0xaaa520e21061e39482c418820c2)] [])
theorem t52447_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,6,0,0,2] [8] [] t52447 = true := by
  decide +kernel
def t52446 : CertTree := (.branch false t87367 [(2,t87368),(5,t87369),(7,t87370)])
theorem t52446_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,6,0,8,2] [] [] t52446 = true := by
  dsimp only [t52446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87367_ok,t87368_ok,t87369_ok,t87370_ok]
  decide +kernel
def t52445 : CertTree := (.branch false t87363 [(2,t87364),(5,t87365),(8,t87366)])
theorem t52445_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,6,8,0,2] [] [] t52445 = true := by
  dsimp only [t52445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87363_ok,t87364_ok,t87365_ok,t87366_ok]
  decide +kernel
def t52444 : CertTree := (.branch false t87359 [(2,t87360),(7,t87361),(8,t87362)])
theorem t52444_ok : checkTreeNode 11 72 9 [1,3,0,5,7,8,6,0,0,2] [] [] t52444 = true := by
  dsimp only [t52444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87359_ok,t87360_ok,t87361_ok,t87362_ok]
  decide +kernel
def t52443 : CertTree := (.conflictDup 0 3 3 5)
theorem t52443_ok : checkTreeNode 11 72 9 [1,3,8,5,7,0,6,0,0,2] [] [] t52443 = true := by
  decide +kernel
def t52442 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44731439882c518828c2),(1667,p 0x548420318c)] [])
theorem t52442_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,6,0,0,2] [8] [] t52442 = true := by
  decide +kernel
def t26883 : CertTree := (.branch false t52457 [(2,t52458),(4,t52459),(5,t52460),(7,t52461)])
theorem t26883_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,0,7,2] [] [] t26883 = true := by
  dsimp only [t26883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52457_ok,t52458_ok,t52459_ok,t52460_ok,t52461_ok]
  decide +kernel
def t26882 : CertTree := (.branch false t52452 [(2,t52453),(4,t52454),(5,t52455),(8,t52456)])
theorem t26882_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,7,0,2] [] [] t26882 = true := by
  dsimp only [t26882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52452_ok,t52453_ok,t52454_ok,t52455_ok,t52456_ok]
  decide +kernel
def t26881 : CertTree := (.branch false t52447 [(2,t52448),(4,t52449),(7,t52450),(8,t52451)])
theorem t26881_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,6,0,0,2] [] [] t26881 = true := by
  dsimp only [t26881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52447_ok,t52448_ok,t52449_ok,t52450_ok,t52451_ok]
  decide +kernel
def t26880 : CertTree := (.branch false t52442 [(2,t52443),(5,t52444),(7,t52445),(8,t52446)])
theorem t26880_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,6,0,0,2] [] [] t26880 = true := by
  dsimp only [t26880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52442_ok,t52443_ok,t52444_ok,t52445_ok,t52446_ok]
  decide +kernel
def t26879 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t26879_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,6,0,0,2] [] [] t26879 = true := by
  decide +kernel
def t26878 : CertTree := (.dual 10003 [(714,p 0x1554a41c89e39482c418820c2),(715,p 0x1554a41c89e31482c418820c2),(714,p 0x29291a294a)] [])
theorem t26878_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,0,0,2] [7] [] t26878 = true := by
  decide +kernel
def t11070 : CertTree := (.branch false t26878 [(2,t26879),(4,t26880),(5,t26881),(7,t26882),(8,t26883)])
theorem t11070_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,6,0,0,2] [] [] t11070 = true := by
  dsimp only [t11070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26878_ok,t26879_ok,t26880_ok,t26881_ok,t26882_ok,t26883_ok]
  decide +kernel
end Pure11L72
