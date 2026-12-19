import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200279 : CertTree := (.conflictDup 4 6 7 9)
theorem t200279_ok : checkTreeNode 12 85 14 [3,1,0,11,8,10,6,13,5,7,2] [] [] t200279 = true := by
  decide +kernel
def t200278 : CertTree := (.conflictDup 1 3 8 11)
theorem t200278_ok : checkTreeNode 12 85 14 [3,1,13,11,8,10,6,0,5,7,2] [] [] t200278 = true := by
  decide +kernel
def t200277 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200277_ok : checkTreeNode 12 85 14 [3,1,0,11,8,10,6,0,5,7,2] [13] [] t200277 = true := by
  decide +kernel
def t200276 : CertTree := (.conflictDup 3 6 6 11)
theorem t200276_ok : checkTreeNode 12 85 14 [3,1,0,10,8,13,6,11,5,7,2] [] [] t200276 = true := by
  decide +kernel
def t200275 : CertTree := (.conflictDup 1 3 8 11)
theorem t200275_ok : checkTreeNode 12 85 14 [3,1,13,10,8,0,6,11,5,7,2] [] [] t200275 = true := by
  decide +kernel
def t200274 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200274_ok : checkTreeNode 12 85 14 [3,1,0,10,8,0,6,11,5,7,2] [13] [] t200274 = true := by
  decide +kernel
def t200273 : CertTree := (.conflictDup 4 7 7 10)
theorem t200273_ok : checkTreeNode 12 85 14 [3,1,0,10,8,11,6,13,5,7,2] [] [] t200273 = true := by
  decide +kernel
def t200272 : CertTree := (.conflictDup 1 3 8 11)
theorem t200272_ok : checkTreeNode 12 85 14 [3,1,13,10,8,11,6,0,5,7,2] [] [] t200272 = true := by
  decide +kernel
def t200271 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200271_ok : checkTreeNode 12 85 14 [3,1,0,10,8,11,6,0,5,7,2] [13] [] t200271 = true := by
  decide +kernel
def t200270 : CertTree := (.conflictDup 4 7 7 11)
theorem t200270_ok : checkTreeNode 12 85 14 [3,1,0,8,11,10,6,13,5,7,2] [] [] t200270 = true := by
  decide +kernel
def t200269 : CertTree := (.conflictDup 1 3 8 11)
theorem t200269_ok : checkTreeNode 12 85 14 [3,1,13,8,11,10,6,0,5,7,2] [] [] t200269 = true := by
  decide +kernel
def t200268 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200268_ok : checkTreeNode 12 85 14 [3,1,0,8,11,10,6,0,5,7,2] [13] [] t200268 = true := by
  decide +kernel
def t200267 : CertTree := (.conflictDup 4 7 7 11)
theorem t200267_ok : checkTreeNode 12 85 14 [3,1,0,8,10,11,6,13,5,7,2] [] [] t200267 = true := by
  decide +kernel
def t200266 : CertTree := (.conflictDup 1 3 8 11)
theorem t200266_ok : checkTreeNode 12 85 14 [3,1,13,8,10,11,6,0,5,7,2] [] [] t200266 = true := by
  decide +kernel
def t200265 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200265_ok : checkTreeNode 12 85 14 [3,1,0,8,10,11,6,0,5,7,2] [13] [] t200265 = true := by
  decide +kernel
def t183361 : CertTree := (.branch false t200277 [(2,t200278),(7,t200279)])
theorem t183361_ok : checkTreeNode 12 85 13 [3,1,0,11,8,10,6,0,5,7,2] [] [] t183361 = true := by
  dsimp only [t183361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200277_ok,t200278_ok,t200279_ok]
  decide +kernel
def t183360 : CertTree := (.branch false t200274 [(2,t200275),(5,t200276)])
theorem t183360_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,6,11,5,7,2] [] [] t183360 = true := by
  dsimp only [t183360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200274_ok,t200275_ok,t200276_ok]
  decide +kernel
def t183359 : CertTree := (.branch false t200271 [(2,t200272),(7,t200273)])
theorem t183359_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,6,0,5,7,2] [] [] t183359 = true := by
  dsimp only [t183359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200271_ok,t200272_ok,t200273_ok]
  decide +kernel
def t183358 : CertTree := (.branch false t200268 [(2,t200269),(7,t200270)])
theorem t183358_ok : checkTreeNode 12 85 13 [3,1,0,8,11,10,6,0,5,7,2] [] [] t183358 = true := by
  dsimp only [t183358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200268_ok,t200269_ok,t200270_ok]
  decide +kernel
def t183357 : CertTree := (.branch false t200265 [(2,t200266),(7,t200267)])
theorem t183357_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,6,0,5,7,2] [] [] t183357 = true := by
  dsimp only [t183357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200265_ok,t200266_ok,t200267_ok]
  decide +kernel
def t183356 : CertTree := (.conflictDup 3 5 6 8)
theorem t183356_ok : checkTreeNode 12 85 13 [3,1,0,10,8,7,6,12,5,9,2] [] [] t183356 = true := by
  decide +kernel
def t183355 : CertTree := (.conflictDup 0 3 8 11)
theorem t183355_ok : checkTreeNode 12 85 13 [3,1,12,10,8,7,6,0,5,9,2] [] [] t183355 = true := by
  decide +kernel
def t183354 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183354_ok : checkTreeNode 12 85 13 [3,1,0,10,8,7,6,0,5,9,2] [12] [] t183354 = true := by
  decide +kernel
def t183353 : CertTree := (.conflictDup 4 6 7 9)
theorem t183353_ok : checkTreeNode 12 85 13 [3,1,0,8,10,7,6,12,5,9,2] [] [] t183353 = true := by
  decide +kernel
def t183352 : CertTree := (.conflictDup 0 3 8 11)
theorem t183352_ok : checkTreeNode 12 85 13 [3,1,12,8,10,7,6,0,5,9,2] [] [] t183352 = true := by
  decide +kernel
def t183351 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183351_ok : checkTreeNode 12 85 13 [3,1,0,8,10,7,6,0,5,9,2] [12] [] t183351 = true := by
  decide +kernel
def t183350 : CertTree := (.conflictDup 3 6 7 11)
theorem t183350_ok : checkTreeNode 12 85 13 [3,1,0,9,7,11,6,12,5,8,2] [] [] t183350 = true := by
  decide +kernel
def t183349 : CertTree := (.conflictDup 1 3 8 10)
theorem t183349_ok : checkTreeNode 12 85 13 [3,1,12,9,7,11,6,0,5,8,2] [] [] t183349 = true := by
  decide +kernel
def t183348 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183348_ok : checkTreeNode 12 85 13 [3,1,0,9,7,11,6,0,5,8,2] [12] [] t183348 = true := by
  decide +kernel
def t183347 : CertTree := (.conflictDup 3 6 7 11)
theorem t183347_ok : checkTreeNode 12 85 13 [3,1,0,7,9,11,6,12,5,8,2] [] [] t183347 = true := by
  decide +kernel
def t183346 : CertTree := (.conflictDup 1 3 8 10)
theorem t183346_ok : checkTreeNode 12 85 13 [3,1,12,7,9,11,6,0,5,8,2] [] [] t183346 = true := by
  decide +kernel
def t183345 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183345_ok : checkTreeNode 12 85 13 [3,1,0,7,9,11,6,0,5,8,2] [12] [] t183345 = true := by
  decide +kernel
def t153442 : CertTree := (.conflictDup 5 7 7 9)
theorem t153442_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,6,11,5,7,2] [] [] t153442 = true := by
  decide +kernel
def t153441 : CertTree := (.advance 8 10 t183361)
theorem t153441_ok : checkTreeNode 12 85 12 [3,1,0,11,8,10,6,0,5,7,2] [] [] t153441 = true := by
  dsimp only [t153441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183361_ok]
  decide +kernel
def t153440 : CertTree := (.conflictDup 1 3 8 10)
theorem t153440_ok : checkTreeNode 12 85 12 [3,1,11,0,8,10,6,0,5,7,2] [] [] t153440 = true := by
  decide +kernel
def t153439 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t153439_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,6,0,5,7,2] [11] [] t153439 = true := by
  decide +kernel
def t153438 : CertTree := (.advance 8 10 t183360)
theorem t153438_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,11,5,7,2] [] [] t153438 = true := by
  dsimp only [t153438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183360_ok]
  decide +kernel
def t153437 : CertTree := (.advance 8 10 t183359)
theorem t153437_ok : checkTreeNode 12 85 12 [3,1,0,10,8,11,6,0,5,7,2] [] [] t153437 = true := by
  dsimp only [t153437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183359_ok]
  decide +kernel
def t153436 : CertTree := (.conflictDup 1 3 8 10)
theorem t153436_ok : checkTreeNode 12 85 12 [3,1,11,10,8,0,6,0,5,7,2] [] [] t153436 = true := by
  decide +kernel
def t153435 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153435_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,0,5,7,2] [11] [] t153435 = true := by
  decide +kernel
def t153434 : CertTree := (.conflictDup 5 7 7 9)
theorem t153434_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,6,11,5,7,2] [] [] t153434 = true := by
  decide +kernel
def t153433 : CertTree := (.advance 8 10 t183358)
theorem t153433_ok : checkTreeNode 12 85 12 [3,1,0,8,11,10,6,0,5,7,2] [] [] t153433 = true := by
  dsimp only [t153433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183358_ok]
  decide +kernel
def t153432 : CertTree := (.conflictDup 1 3 8 10)
theorem t153432_ok : checkTreeNode 12 85 12 [3,1,11,8,0,10,6,0,5,7,2] [] [] t153432 = true := by
  decide +kernel
def t153431 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153431_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,6,0,5,7,2] [11] [] t153431 = true := by
  decide +kernel
def t153430 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t153430_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,11,5,7,2] [] [] t153430 = true := by
  decide +kernel
def t153429 : CertTree := (.advance 8 10 t183357)
theorem t153429_ok : checkTreeNode 12 85 12 [3,1,0,8,10,11,6,0,5,7,2] [] [] t153429 = true := by
  dsimp only [t153429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183357_ok]
  decide +kernel
def t153428 : CertTree := (.conflictDup 1 3 8 10)
theorem t153428_ok : checkTreeNode 12 85 12 [3,1,11,8,10,0,6,0,5,7,2] [] [] t153428 = true := by
  decide +kernel
def t153427 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153427_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,0,5,7,2] [11] [] t153427 = true := by
  decide +kernel
def t153426 : CertTree := (.branch false t183354 [(2,t183355),(7,t183356)])
theorem t153426_ok : checkTreeNode 12 85 12 [3,1,0,10,8,7,6,0,5,9,2] [] [] t153426 = true := by
  dsimp only [t153426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183354_ok,t183355_ok,t183356_ok]
  decide +kernel
def t153425 : CertTree := (.branch false t183351 [(2,t183352),(7,t183353)])
theorem t153425_ok : checkTreeNode 12 85 12 [3,1,0,8,10,7,6,0,5,9,2] [] [] t153425 = true := by
  dsimp only [t153425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183351_ok,t183352_ok,t183353_ok]
  decide +kernel
def t153424 : CertTree := (.conflictDup 3 5 7 9)
theorem t153424_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,6,11,5,8,2] [] [] t153424 = true := by
  decide +kernel
def t153423 : CertTree := (.branch false t183348 [(2,t183349),(7,t183350)])
theorem t153423_ok : checkTreeNode 12 85 12 [3,1,0,9,7,11,6,0,5,8,2] [] [] t153423 = true := by
  dsimp only [t153423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183348_ok,t183349_ok,t183350_ok]
  decide +kernel
def t153422 : CertTree := (.conflictDup 0 3 8 11)
theorem t153422_ok : checkTreeNode 12 85 12 [3,1,11,9,7,0,6,0,5,8,2] [] [] t153422 = true := by
  decide +kernel
def t153421 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153421_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,6,0,5,8,2] [11] [] t153421 = true := by
  decide +kernel
def t153420 : CertTree := (.conflictDup 0 3 9 11)
theorem t153420_ok : checkTreeNode 12 85 12 [3,1,9,0,7,8,6,0,5,11,2] [] [] t153420 = true := by
  decide +kernel
def t153419 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c78c41862082902),(2,p 0x5cb5242908)] [])
theorem t153419_ok : checkTreeNode 12 85 12 [3,1,9,0,7,8,6,11,5,0,2] [] [] t153419 = true := by
  decide +kernel
def t153418 : CertTree := (.conflictDup 1 4 4 7)
theorem t153418_ok : checkTreeNode 12 85 12 [3,1,9,11,7,8,6,0,5,0,2] [] [] t153418 = true := by
  decide +kernel
def t153417 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t153417_ok : checkTreeNode 12 85 12 [3,1,9,0,7,8,6,0,5,0,2] [11] [] t153417 = true := by
  decide +kernel
def t153416 : CertTree := (.conflictDup 5 7 8 10)
theorem t153416_ok : checkTreeNode 12 85 12 [3,1,8,0,7,10,6,0,5,11,2] [] [] t153416 = true := by
  decide +kernel
def t153415 : CertTree := (.conflictDup 5 7 7 9)
theorem t153415_ok : checkTreeNode 12 85 12 [3,1,8,0,7,10,6,11,5,0,2] [] [] t153415 = true := by
  decide +kernel
def t153414 : CertTree := (.conflictDup 0 4 4 7)
theorem t153414_ok : checkTreeNode 12 85 12 [3,1,8,11,7,10,6,0,5,0,2] [] [] t153414 = true := by
  decide +kernel
def t153413 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t153413_ok : checkTreeNode 12 85 12 [3,1,8,0,7,10,6,0,5,0,2] [11] [] t153413 = true := by
  decide +kernel
def t153412 : CertTree := (.conflictDup 3 5 7 9)
theorem t153412_ok : checkTreeNode 12 85 12 [3,1,0,7,9,0,6,11,5,8,2] [] [] t153412 = true := by
  decide +kernel
def t153411 : CertTree := (.branch false t183345 [(2,t183346),(7,t183347)])
theorem t153411_ok : checkTreeNode 12 85 12 [3,1,0,7,9,11,6,0,5,8,2] [] [] t153411 = true := by
  dsimp only [t153411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183345_ok,t183346_ok,t183347_ok]
  decide +kernel
def t153410 : CertTree := (.conflictDup 0 3 8 11)
theorem t153410_ok : checkTreeNode 12 85 12 [3,1,11,7,9,0,6,0,5,8,2] [] [] t153410 = true := by
  decide +kernel
def t153409 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153409_ok : checkTreeNode 12 85 12 [3,1,0,7,9,0,6,0,5,8,2] [11] [] t153409 = true := by
  decide +kernel
def t113899 : CertTree := (.conflictDup 3 5 8 11)
theorem t113899_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,0,6,5,10,2] [] [] t113899 = true := by
  decide +kernel
def t113898 : CertTree := (.conflictDup 3 5 5 7)
theorem t113898_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,10,6,5,0,2] [] [] t113898 = true := by
  decide +kernel
def t113897 : CertTree := (.conflictDup 1 3 7 9)
theorem t113897_ok : checkTreeNode 12 85 11 [3,1,10,9,8,7,0,6,5,0,2] [] [] t113897 = true := by
  decide +kernel
def t113896 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113896_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,0,6,5,0,2] [10] [] t113896 = true := by
  decide +kernel
def t113895 : CertTree := (.conflictDup 3 5 8 11)
theorem t113895_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,0,6,5,10,2] [] [] t113895 = true := by
  decide +kernel
def t113894 : CertTree := (.conflictDup 4 6 6 8)
theorem t113894_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,10,6,5,0,2] [] [] t113894 = true := by
  decide +kernel
def t113893 : CertTree := (.conflictDup 1 3 7 9)
theorem t113893_ok : checkTreeNode 12 85 11 [3,1,10,8,9,7,0,6,5,0,2] [] [] t113893 = true := by
  decide +kernel
def t113892 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113892_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,0,6,5,0,2] [10] [] t113892 = true := by
  decide +kernel
def t113891 : CertTree := (.conflictDup 4 6 8 10)
theorem t113891_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,0,6,5,10,2] [] [] t113891 = true := by
  decide +kernel
def t113890 : CertTree := (.conflictDup 3 5 6 8)
theorem t113890_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,10,6,5,0,2] [] [] t113890 = true := by
  decide +kernel
def t113889 : CertTree := (.conflictDup 1 3 7 9)
theorem t113889_ok : checkTreeNode 12 85 11 [3,1,10,9,7,8,0,6,5,0,2] [] [] t113889 = true := by
  decide +kernel
def t113888 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113888_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,0,6,5,0,2] [10] [] t113888 = true := by
  decide +kernel
def t113887 : CertTree := (.conflictDup 3 5 8 10)
theorem t113887_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,0,6,5,10,2] [] [] t113887 = true := by
  decide +kernel
def t113886 : CertTree := (.conflictDup 4 6 6 8)
theorem t113886_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,10,6,5,0,2] [] [] t113886 = true := by
  decide +kernel
def t113885 : CertTree := (.conflictDup 1 3 7 9)
theorem t113885_ok : checkTreeNode 12 85 11 [3,1,10,8,7,9,0,6,5,0,2] [] [] t113885 = true := by
  decide +kernel
def t113884 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113884_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,0,6,5,0,2] [10] [] t113884 = true := by
  decide +kernel
def t113883 : CertTree := (.conflictDup 4 6 8 11)
theorem t113883_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,0,6,5,10,2] [] [] t113883 = true := by
  decide +kernel
def t113882 : CertTree := (.conflictDup 3 5 6 8)
theorem t113882_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,10,6,5,0,2] [] [] t113882 = true := by
  decide +kernel
def t113881 : CertTree := (.conflictDup 1 3 7 9)
theorem t113881_ok : checkTreeNode 12 85 11 [3,1,10,7,9,8,0,6,5,0,2] [] [] t113881 = true := by
  decide +kernel
def t113880 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113880_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,0,6,5,0,2] [10] [] t113880 = true := by
  decide +kernel
def t113879 : CertTree := (.conflictDup 4 6 8 11)
theorem t113879_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,0,6,5,10,2] [] [] t113879 = true := by
  decide +kernel
def t113878 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113878_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,10,6,5,0,2] [] [] t113878 = true := by
  decide +kernel
def t113877 : CertTree := (.conflictDup 1 3 7 9)
theorem t113877_ok : checkTreeNode 12 85 11 [3,1,10,7,8,9,0,6,5,0,2] [] [] t113877 = true := by
  decide +kernel
def t113876 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113876_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,0,6,5,0,2] [10] [] t113876 = true := by
  decide +kernel
def t113875 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t113875_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,10,5,7,2] [] [] t113875 = true := by
  decide +kernel
def t113874 : CertTree := (.branch false t153439 [(2,t153440),(3,t153441),(7,t153442)])
theorem t113874_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,6,0,5,7,2] [] [] t113874 = true := by
  dsimp only [t113874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153439_ok,t153440_ok,t153441_ok,t153442_ok]
  decide +kernel
def t113873 : CertTree := (.branch false t153435 [(2,t153436),(5,t153437),(7,t153438)])
theorem t113873_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,6,0,5,7,2] [] [] t113873 = true := by
  dsimp only [t113873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153435_ok,t153436_ok,t153437_ok,t153438_ok]
  decide +kernel
def t113872 : CertTree := (.conflictDup 0 3 8 11)
theorem t113872_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,6,0,5,7,2] [] [] t113872 = true := by
  decide +kernel
def t113871 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t113871_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,0,5,7,2] [10] [] t113871 = true := by
  decide +kernel
def t113870 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t113870_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,10,5,7,2] [] [] t113870 = true := by
  decide +kernel
def t113869 : CertTree := (.branch false t153431 [(2,t153432),(4,t153433),(7,t153434)])
theorem t113869_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,6,0,5,7,2] [] [] t113869 = true := by
  dsimp only [t113869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153431_ok,t153432_ok,t153433_ok,t153434_ok]
  decide +kernel
def t113868 : CertTree := (.branch false t153427 [(2,t153428),(5,t153429),(7,t153430)])
theorem t113868_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,6,0,5,7,2] [] [] t113868 = true := by
  dsimp only [t113868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153427_ok,t153428_ok,t153429_ok,t153430_ok]
  decide +kernel
def t113867 : CertTree := (.conflictDup 0 3 8 11)
theorem t113867_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,6,0,5,7,2] [] [] t113867 = true := by
  decide +kernel
def t113866 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113866_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,0,5,7,2] [10] [] t113866 = true := by
  decide +kernel
def t113865 : CertTree := (.conflictDup 6 8 8 11)
theorem t113865_ok : checkTreeNode 12 85 11 [3,1,0,0,8,7,6,10,5,9,2] [] [] t113865 = true := by
  decide +kernel
def t113864 : CertTree := (.advance 9 11 t153426)
theorem t113864_ok : checkTreeNode 12 85 11 [3,1,0,10,8,7,6,0,5,9,2] [] [] t113864 = true := by
  dsimp only [t113864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153426_ok]
  decide +kernel
def t113863 : CertTree := (.conflictDup 1 3 9 11)
theorem t113863_ok : checkTreeNode 12 85 11 [3,1,10,0,8,7,6,0,5,9,2] [] [] t113863 = true := by
  decide +kernel
def t113862 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t113862_ok : checkTreeNode 12 85 11 [3,1,0,0,8,7,6,0,5,9,2] [10] [] t113862 = true := by
  decide +kernel
def t113861 : CertTree := (.conflictDup 3 5 8 11)
theorem t113861_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,6,0,5,10,2] [] [] t113861 = true := by
  decide +kernel
def t113860 : CertTree := (.conflictDup 4 6 7 9)
theorem t113860_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,6,10,5,0,2] [] [] t113860 = true := by
  decide +kernel
def t113859 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t113859_ok : checkTreeNode 12 85 11 [3,1,10,9,8,7,6,0,5,0,2] [] [] t113859 = true := by
  decide +kernel
def t113858 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113858_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,6,0,5,0,2] [10] [] t113858 = true := by
  decide +kernel
def t113857 : CertTree := (.conflictDup 6 8 8 11)
theorem t113857_ok : checkTreeNode 12 85 11 [3,1,0,8,0,7,6,10,5,9,2] [] [] t113857 = true := by
  decide +kernel
def t113856 : CertTree := (.advance 9 11 t153425)
theorem t113856_ok : checkTreeNode 12 85 11 [3,1,0,8,10,7,6,0,5,9,2] [] [] t113856 = true := by
  dsimp only [t113856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153425_ok]
  decide +kernel
def t113855 : CertTree := (.conflictDup 1 3 9 11)
theorem t113855_ok : checkTreeNode 12 85 11 [3,1,10,8,0,7,6,0,5,9,2] [] [] t113855 = true := by
  decide +kernel
def t113854 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113854_ok : checkTreeNode 12 85 11 [3,1,0,8,0,7,6,0,5,9,2] [10] [] t113854 = true := by
  decide +kernel
def t113853 : CertTree := (.conflictDup 3 5 8 11)
theorem t113853_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,6,0,5,10,2] [] [] t113853 = true := by
  decide +kernel
def t113852 : CertTree := (.conflictDup 4 6 6 8)
theorem t113852_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,6,10,5,0,2] [] [] t113852 = true := by
  decide +kernel
def t113851 : CertTree := (.conflictDup 0 4 4 7)
theorem t113851_ok : checkTreeNode 12 85 11 [3,1,10,8,9,7,6,0,5,0,2] [] [] t113851 = true := by
  decide +kernel
def t113850 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113850_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,6,0,5,0,2] [10] [] t113850 = true := by
  decide +kernel
def t113849 : CertTree := (.branch false t153421 [(2,t153422),(5,t153423),(7,t153424)])
theorem t113849_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,6,0,5,8,2] [] [] t113849 = true := by
  dsimp only [t113849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153421_ok,t153422_ok,t153423_ok,t153424_ok]
  decide +kernel
def t113848 : CertTree := (.conflictDup 4 6 8 10)
theorem t113848_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,6,0,5,10,2] [] [] t113848 = true := by
  decide +kernel
def t113847 : CertTree := (.conflictDup 4 6 7 9)
theorem t113847_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,6,10,5,0,2] [] [] t113847 = true := by
  decide +kernel
def t113846 : CertTree := (.conflictDup 0 3 5 7)
theorem t113846_ok : checkTreeNode 12 85 11 [3,1,10,9,7,8,6,0,5,0,2] [] [] t113846 = true := by
  decide +kernel
def t113845 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113845_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,6,0,5,0,2] [10] [] t113845 = true := by
  decide +kernel
def t113844 : CertTree := (.branch false t153417 [(3,t153418),(7,t153419),(9,t153420)])
theorem t113844_ok : checkTreeNode 12 85 11 [3,1,9,0,7,8,6,0,5,0,2] [] [] t113844 = true := by
  dsimp only [t113844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153417_ok,t153418_ok,t153419_ok,t153420_ok]
  decide +kernel
def t113843 : CertTree := (.conflictDup 6 8 8 11)
theorem t113843_ok : checkTreeNode 12 85 11 [3,1,0,8,7,0,6,10,5,9,2] [] [] t113843 = true := by
  decide +kernel
def t113842 : CertTree := (.conflictDup 5 7 8 11)
theorem t113842_ok : checkTreeNode 12 85 11 [3,1,0,8,7,10,6,0,5,9,2] [] [] t113842 = true := by
  decide +kernel
def t113841 : CertTree := (.conflictDup 1 3 9 11)
theorem t113841_ok : checkTreeNode 12 85 11 [3,1,10,8,7,0,6,0,5,9,2] [] [] t113841 = true := by
  decide +kernel
def t113840 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113840_ok : checkTreeNode 12 85 11 [3,1,0,8,7,0,6,0,5,9,2] [10] [] t113840 = true := by
  decide +kernel
def t113839 : CertTree := (.conflictDup 0 3 9 11)
theorem t113839_ok : checkTreeNode 12 85 11 [3,1,8,0,7,0,6,0,5,10,2] [] [] t113839 = true := by
  decide +kernel
def t113838 : CertTree := (.dual 10004 [(938,p 0xb96a48b5205a8e4c831468a41852082902),(312,p 0x172d4922398a2c420c2104),(313,p 0x2e5a923c63142108)] [])
theorem t113838_ok : checkTreeNode 12 85 11 [3,1,8,0,7,0,6,10,5,0,2] [] [] t113838 = true := by
  decide +kernel
def t113837 : CertTree := (.branch false t153413 [(3,t153414),(7,t153415),(9,t153416)])
theorem t113837_ok : checkTreeNode 12 85 11 [3,1,8,0,7,10,6,0,5,0,2] [] [] t113837 = true := by
  dsimp only [t113837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153413_ok,t153414_ok,t153415_ok,t153416_ok]
  decide +kernel
def t113836 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t113836_ok : checkTreeNode 12 85 11 [3,1,8,10,7,0,6,0,5,0,2] [] [] t113836 = true := by
  decide +kernel
def t113835 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t113835_ok : checkTreeNode 12 85 11 [3,1,8,0,7,0,6,0,5,0,2] [10] [] t113835 = true := by
  decide +kernel
def t113834 : CertTree := (.branch false t153409 [(2,t153410),(5,t153411),(7,t153412)])
theorem t113834_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,6,0,5,8,2] [] [] t113834 = true := by
  dsimp only [t113834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153409_ok,t153410_ok,t153411_ok,t153412_ok]
  decide +kernel
def t113833 : CertTree := (.conflictDup 4 6 8 11)
theorem t113833_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,6,0,5,10,2] [] [] t113833 = true := by
  decide +kernel
def t113832 : CertTree := (.conflictDup 3 5 6 8)
theorem t113832_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,6,10,5,0,2] [] [] t113832 = true := by
  decide +kernel
def t113831 : CertTree := (.conflictDup 0 3 5 7)
theorem t113831_ok : checkTreeNode 12 85 11 [3,1,10,7,9,8,6,0,5,0,2] [] [] t113831 = true := by
  decide +kernel
def t113830 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113830_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,6,0,5,0,2] [10] [] t113830 = true := by
  decide +kernel
def t113829 : CertTree := (.conflictDup 6 8 8 11)
theorem t113829_ok : checkTreeNode 12 85 11 [3,1,0,7,8,0,6,10,5,9,2] [] [] t113829 = true := by
  decide +kernel
def t113828 : CertTree := (.conflictDup 5 7 8 11)
theorem t113828_ok : checkTreeNode 12 85 11 [3,1,0,7,8,10,6,0,5,9,2] [] [] t113828 = true := by
  decide +kernel
def t113827 : CertTree := (.conflictDup 1 3 9 11)
theorem t113827_ok : checkTreeNode 12 85 11 [3,1,10,7,8,0,6,0,5,9,2] [] [] t113827 = true := by
  decide +kernel
def t113826 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113826_ok : checkTreeNode 12 85 11 [3,1,0,7,8,0,6,0,5,9,2] [10] [] t113826 = true := by
  decide +kernel
def t75019 : CertTree := (.conflictDup 7 9 9 11)
theorem t75019_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,0,6,5,9,2] [] [] t75019 = true := by
  decide +kernel
def t75018 : CertTree := (.conflictDup 4 6 6 8)
theorem t75018_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,9,6,5,0,2] [] [] t75018 = true := by
  decide +kernel
def t75017 : CertTree := (.branch false t113896 [(2,t113897),(6,t113898),(9,t113899)])
theorem t75017_ok : checkTreeNode 12 85 10 [3,1,0,9,8,7,0,6,5,0,2] [] [] t75017 = true := by
  dsimp only [t75017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113896_ok,t113897_ok,t113898_ok,t113899_ok]
  decide +kernel
def t75016 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t75016_ok : checkTreeNode 12 85 10 [3,1,9,0,8,7,0,6,5,0,2] [] [] t75016 = true := by
  decide +kernel
def t75015 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75015_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,0,6,5,0,2] [9] [] t75015 = true := by
  decide +kernel
def t75014 : CertTree := (.conflictDup 7 9 9 11)
theorem t75014_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,0,6,5,9,2] [] [] t75014 = true := by
  decide +kernel
def t75013 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75013_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,9,6,5,0,2] [] [] t75013 = true := by
  decide +kernel
def t75012 : CertTree := (.branch false t113892 [(2,t113893),(6,t113894),(9,t113895)])
theorem t75012_ok : checkTreeNode 12 85 10 [3,1,0,8,9,7,0,6,5,0,2] [] [] t75012 = true := by
  dsimp only [t75012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113892_ok,t113893_ok,t113894_ok,t113895_ok]
  decide +kernel
def t75011 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t75011_ok : checkTreeNode 12 85 10 [3,1,9,8,0,7,0,6,5,0,2] [] [] t75011 = true := by
  decide +kernel
def t75010 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75010_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,0,6,5,0,2] [9] [] t75010 = true := by
  decide +kernel
def t75009 : CertTree := (.conflictDup 7 9 9 11)
theorem t75009_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,0,6,5,9,2] [] [] t75009 = true := by
  decide +kernel
def t75008 : CertTree := (.conflictDup 4 6 6 8)
theorem t75008_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,9,6,5,0,2] [] [] t75008 = true := by
  decide +kernel
def t75007 : CertTree := (.branch false t113888 [(2,t113889),(6,t113890),(9,t113891)])
theorem t75007_ok : checkTreeNode 12 85 10 [3,1,0,9,7,8,0,6,5,0,2] [] [] t75007 = true := by
  dsimp only [t75007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113888_ok,t113889_ok,t113890_ok,t113891_ok]
  decide +kernel
def t75006 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t75006_ok : checkTreeNode 12 85 10 [3,1,9,0,7,8,0,6,5,0,2] [] [] t75006 = true := by
  decide +kernel
def t75005 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75005_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,0,6,5,0,2] [9] [] t75005 = true := by
  decide +kernel
def t75004 : CertTree := (.conflictDup 7 9 9 11)
theorem t75004_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,0,6,5,9,2] [] [] t75004 = true := by
  decide +kernel
def t75003 : CertTree := (.conflictDup 3 5 6 8)
theorem t75003_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,9,6,5,0,2] [] [] t75003 = true := by
  decide +kernel
def t75002 : CertTree := (.branch false t113884 [(2,t113885),(6,t113886),(9,t113887)])
theorem t75002_ok : checkTreeNode 12 85 10 [3,1,0,8,7,9,0,6,5,0,2] [] [] t75002 = true := by
  dsimp only [t75002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113884_ok,t113885_ok,t113886_ok,t113887_ok]
  decide +kernel
def t75001 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t75001_ok : checkTreeNode 12 85 10 [3,1,9,8,7,0,0,6,5,0,2] [] [] t75001 = true := by
  decide +kernel
def t75000 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t75000_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,0,6,5,0,2] [9] [] t75000 = true := by
  decide +kernel
def t74999 : CertTree := (.conflictDup 7 9 9 11)
theorem t74999_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,0,6,5,9,2] [] [] t74999 = true := by
  decide +kernel
def t74998 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74998_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,9,6,5,0,2] [] [] t74998 = true := by
  decide +kernel
def t74997 : CertTree := (.branch false t113880 [(2,t113881),(6,t113882),(9,t113883)])
theorem t74997_ok : checkTreeNode 12 85 10 [3,1,0,7,9,8,0,6,5,0,2] [] [] t74997 = true := by
  dsimp only [t74997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113880_ok,t113881_ok,t113882_ok,t113883_ok]
  decide +kernel
def t74996 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t74996_ok : checkTreeNode 12 85 10 [3,1,9,7,0,8,0,6,5,0,2] [] [] t74996 = true := by
  decide +kernel
def t74995 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74995_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,0,6,5,0,2] [9] [] t74995 = true := by
  decide +kernel
def t74994 : CertTree := (.conflictDup 7 9 9 11)
theorem t74994_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,0,6,5,9,2] [] [] t74994 = true := by
  decide +kernel
def t74993 : CertTree := (.conflictDup 3 5 6 8)
theorem t74993_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,9,6,5,0,2] [] [] t74993 = true := by
  decide +kernel
def t74992 : CertTree := (.branch false t113876 [(2,t113877),(6,t113878),(9,t113879)])
theorem t74992_ok : checkTreeNode 12 85 10 [3,1,0,7,8,9,0,6,5,0,2] [] [] t74992 = true := by
  dsimp only [t74992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113876_ok,t113877_ok,t113878_ok,t113879_ok]
  decide +kernel
def t74991 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t74991_ok : checkTreeNode 12 85 10 [3,1,9,7,8,0,0,6,5,0,2] [] [] t74991 = true := by
  decide +kernel
def t74990 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t74990_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,0,6,5,0,2] [9] [] t74990 = true := by
  decide +kernel
def t74989 : CertTree := (.branch false t113871 [(2,t113872),(3,t113873),(5,t113874),(7,t113875)])
theorem t74989_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,6,0,5,7,2] [] [] t74989 = true := by
  dsimp only [t74989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113871_ok,t113872_ok,t113873_ok,t113874_ok,t113875_ok]
  decide +kernel
def t74988 : CertTree := (.branch false t113866 [(2,t113867),(4,t113868),(5,t113869),(7,t113870)])
theorem t74988_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,6,0,5,7,2] [] [] t74988 = true := by
  dsimp only [t74988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113866_ok,t113867_ok,t113868_ok,t113869_ok,t113870_ok]
  decide +kernel
def t74987 : CertTree := (.branch false t113862 [(2,t113863),(3,t113864),(7,t113865)])
theorem t74987_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,6,0,5,9,2] [] [] t74987 = true := by
  dsimp only [t74987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113862_ok,t113863_ok,t113864_ok,t113865_ok]
  decide +kernel
def t74986 : CertTree := (.conflictDup 4 6 6 8)
theorem t74986_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,6,9,5,0,2] [] [] t74986 = true := by
  decide +kernel
def t74985 : CertTree := (.branch false t113858 [(2,t113859),(7,t113860),(9,t113861)])
theorem t74985_ok : checkTreeNode 12 85 10 [3,1,0,9,8,7,6,0,5,0,2] [] [] t74985 = true := by
  dsimp only [t74985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113858_ok,t113859_ok,t113860_ok,t113861_ok]
  decide +kernel
def t74984 : CertTree := (.conflictDup 0 3 5 7)
theorem t74984_ok : checkTreeNode 12 85 10 [3,1,9,0,8,7,6,0,5,0,2] [] [] t74984 = true := by
  decide +kernel
def t74983 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74983_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,6,0,5,0,2] [9] [] t74983 = true := by
  decide +kernel
def t74982 : CertTree := (.branch false t113854 [(2,t113855),(4,t113856),(7,t113857)])
theorem t74982_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,6,0,5,9,2] [] [] t74982 = true := by
  dsimp only [t74982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113854_ok,t113855_ok,t113856_ok,t113857_ok]
  decide +kernel
def t74981 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74981_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,6,9,5,0,2] [] [] t74981 = true := by
  decide +kernel
def t74980 : CertTree := (.branch false t113850 [(2,t113851),(7,t113852),(9,t113853)])
theorem t74980_ok : checkTreeNode 12 85 10 [3,1,0,8,9,7,6,0,5,0,2] [] [] t74980 = true := by
  dsimp only [t74980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113850_ok,t113851_ok,t113852_ok,t113853_ok]
  decide +kernel
def t74979 : CertTree := (.conflictDup 0 3 5 7)
theorem t74979_ok : checkTreeNode 12 85 10 [3,1,9,8,0,7,6,0,5,0,2] [] [] t74979 = true := by
  decide +kernel
def t74978 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74978_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,6,0,5,0,2] [9] [] t74978 = true := by
  decide +kernel
def t74977 : CertTree := (.conflictDup 6 8 8 11)
theorem t74977_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,6,9,5,8,2] [] [] t74977 = true := by
  decide +kernel
def t74976 : CertTree := (.conflictDup 5 7 8 11)
theorem t74976_ok : checkTreeNode 12 85 10 [3,1,0,0,7,9,6,0,5,8,2] [] [] t74976 = true := by
  decide +kernel
def t74975 : CertTree := (.advance 9 11 t113849)
theorem t74975_ok : checkTreeNode 12 85 10 [3,1,0,9,7,0,6,0,5,8,2] [] [] t74975 = true := by
  dsimp only [t74975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113849_ok]
  decide +kernel
def t74974 : CertTree := (.conflictDup 1 3 9 11)
theorem t74974_ok : checkTreeNode 12 85 10 [3,1,9,0,7,0,6,0,5,8,2] [] [] t74974 = true := by
  decide +kernel
def t74973 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t74973_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,6,0,5,8,2] [9] [] t74973 = true := by
  decide +kernel
def t74972 : CertTree := (.conflictDup 5 7 8 10)
theorem t74972_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,6,0,5,9,2] [] [] t74972 = true := by
  decide +kernel
def t74971 : CertTree := (.conflictDup 5 7 7 9)
theorem t74971_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,6,9,5,0,2] [] [] t74971 = true := by
  decide +kernel
def t74970 : CertTree := (.branch false t113845 [(2,t113846),(7,t113847),(9,t113848)])
theorem t74970_ok : checkTreeNode 12 85 10 [3,1,0,9,7,8,6,0,5,0,2] [] [] t74970 = true := by
  dsimp only [t74970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113845_ok,t113846_ok,t113847_ok,t113848_ok]
  decide +kernel
def t74969 : CertTree := (.advance 1 3 t113844)
theorem t74969_ok : checkTreeNode 12 85 10 [3,1,9,0,7,8,6,0,5,0,2] [] [] t74969 = true := by
  dsimp only [t74969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113844_ok]
  decide +kernel
def t74968 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74968_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,6,0,5,0,2] [9] [] t74968 = true := by
  decide +kernel
def t74967 : CertTree := (.branch false t113840 [(2,t113841),(5,t113842),(7,t113843)])
theorem t74967_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,6,0,5,9,2] [] [] t74967 = true := by
  dsimp only [t74967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113840_ok,t113841_ok,t113842_ok,t113843_ok]
  decide +kernel
def t74966 : CertTree := (.conflictDup 3 5 6 8)
theorem t74966_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,6,9,5,0,2] [] [] t74966 = true := by
  decide +kernel
def t74965 : CertTree := (.conflictDup 3 5 5 7)
theorem t74965_ok : checkTreeNode 12 85 10 [3,1,0,8,7,9,6,0,5,0,2] [] [] t74965 = true := by
  decide +kernel
def t74964 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t74964_ok : checkTreeNode 12 85 10 [3,1,9,8,7,0,6,0,5,0,2] [] [] t74964 = true := by
  decide +kernel
def t74963 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74963_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,6,0,5,0,2] [9] [] t74963 = true := by
  decide +kernel
def t74962 : CertTree := (.branch false t113835 [(3,t113836),(5,t113837),(7,t113838),(9,t113839)])
theorem t74962_ok : checkTreeNode 12 85 10 [3,1,8,0,7,0,6,0,5,0,2] [] [] t74962 = true := by
  dsimp only [t74962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113835_ok,t113836_ok,t113837_ok,t113838_ok,t113839_ok]
  decide +kernel
def t74961 : CertTree := (.conflictDup 6 8 8 11)
theorem t74961_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,6,9,5,8,2] [] [] t74961 = true := by
  decide +kernel
def t74960 : CertTree := (.conflictDup 5 7 8 11)
theorem t74960_ok : checkTreeNode 12 85 10 [3,1,0,7,0,9,6,0,5,8,2] [] [] t74960 = true := by
  decide +kernel
def t74959 : CertTree := (.advance 9 11 t113834)
theorem t74959_ok : checkTreeNode 12 85 10 [3,1,0,7,9,0,6,0,5,8,2] [] [] t74959 = true := by
  dsimp only [t74959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113834_ok]
  decide +kernel
def t74958 : CertTree := (.conflictDup 1 3 9 11)
theorem t74958_ok : checkTreeNode 12 85 10 [3,1,9,7,0,0,6,0,5,8,2] [] [] t74958 = true := by
  decide +kernel
def t74957 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t74957_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,6,0,5,8,2] [9] [] t74957 = true := by
  decide +kernel
def t74956 : CertTree := (.conflictDup 5 7 8 10)
theorem t74956_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,6,0,5,9,2] [] [] t74956 = true := by
  decide +kernel
def t74955 : CertTree := (.conflictDup 5 7 7 9)
theorem t74955_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,6,9,5,0,2] [] [] t74955 = true := by
  decide +kernel
def t74954 : CertTree := (.branch false t113830 [(2,t113831),(7,t113832),(9,t113833)])
theorem t74954_ok : checkTreeNode 12 85 10 [3,1,0,7,9,8,6,0,5,0,2] [] [] t74954 = true := by
  dsimp only [t74954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113830_ok,t113831_ok,t113832_ok,t113833_ok]
  decide +kernel
def t74953 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74953_ok : checkTreeNode 12 85 10 [3,1,9,7,0,8,6,0,5,0,2] [] [] t74953 = true := by
  decide +kernel
def t74952 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74952_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,6,0,5,0,2] [9] [] t74952 = true := by
  decide +kernel
def t74951 : CertTree := (.branch false t113826 [(2,t113827),(5,t113828),(7,t113829)])
theorem t74951_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,6,0,5,9,2] [] [] t74951 = true := by
  dsimp only [t74951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113826_ok,t113827_ok,t113828_ok,t113829_ok]
  decide +kernel
def t74950 : CertTree := (.conflictDup 3 5 6 8)
theorem t74950_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,6,9,5,0,2] [] [] t74950 = true := by
  decide +kernel
def t74949 : CertTree := (.conflictDup 3 5 5 7)
theorem t74949_ok : checkTreeNode 12 85 10 [3,1,0,7,8,9,6,0,5,0,2] [] [] t74949 = true := by
  decide +kernel
def t74948 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t74948_ok : checkTreeNode 12 85 10 [3,1,9,7,8,0,6,0,5,0,2] [] [] t74948 = true := by
  decide +kernel
def t74947 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74947_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,6,0,5,0,2] [9] [] t74947 = true := by
  decide +kernel
def t40372 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40372_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,0,6,5,8,2] [] [] t40372 = true := by
  decide +kernel
def t40371 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40371_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,8,6,5,0,2] [] [] t40371 = true := by
  decide +kernel
def t40370 : CertTree := (.branch false t75015 [(2,t75016),(3,t75017),(6,t75018),(9,t75019)])
theorem t40370_ok : checkTreeNode 12 85 9 [3,1,0,0,8,7,0,6,5,0,2] [] [] t40370 = true := by
  dsimp only [t40370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75015_ok,t75016_ok,t75017_ok,t75018_ok,t75019_ok]
  decide +kernel
def t40369 : CertTree := (.branch false t75010 [(2,t75011),(4,t75012),(6,t75013),(9,t75014)])
theorem t40369_ok : checkTreeNode 12 85 9 [3,1,0,8,0,7,0,6,5,0,2] [] [] t40369 = true := by
  dsimp only [t40369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75010_ok,t75011_ok,t75012_ok,t75013_ok,t75014_ok]
  decide +kernel
def t40368 : CertTree := (.dual 10003 [(1053,p 0x172d4916a41324e61e68a41852082102),(526,p 0xb94a4911ce61a2108),(526,p 0x5a941ce71a2108),(527,p 0x5a941ce7162108)] [])
theorem t40368_ok : checkTreeNode 12 85 9 [3,1,8,0,0,7,0,6,5,0,2] [] [] t40368 = true := by
  decide +kernel
def t40367 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t40367_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,0,6,5,0,2] [8] [] t40367 = true := by
  decide +kernel
def t40366 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t40366_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,0,6,5,8,2] [] [] t40366 = true := by
  decide +kernel
def t40365 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40365_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,8,6,5,0,2] [] [] t40365 = true := by
  decide +kernel
def t40364 : CertTree := (.branch false t75005 [(2,t75006),(3,t75007),(6,t75008),(9,t75009)])
theorem t40364_ok : checkTreeNode 12 85 9 [3,1,0,0,7,8,0,6,5,0,2] [] [] t40364 = true := by
  dsimp only [t40364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75005_ok,t75006_ok,t75007_ok,t75008_ok,t75009_ok]
  decide +kernel
def t40363 : CertTree := (.branch false t75000 [(2,t75001),(5,t75002),(6,t75003),(9,t75004)])
theorem t40363_ok : checkTreeNode 12 85 9 [3,1,0,8,7,0,0,6,5,0,2] [] [] t40363 = true := by
  dsimp only [t40363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75000_ok,t75001_ok,t75002_ok,t75003_ok,t75004_ok]
  decide +kernel
def t40362 : CertTree := (.dual 10003 [(870,p 0x172d4916a4134c831468a41852082902),(434,p 0x16a50f3463142108),(1739,p 0x5a943c63182108),(435,p 0x294a1e318c)] [])
theorem t40362_ok : checkTreeNode 12 85 9 [3,1,8,0,7,0,0,6,5,0,2] [] [] t40362 = true := by
  decide +kernel
def t40361 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t40361_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,0,6,5,0,2] [8] [] t40361 = true := by
  decide +kernel
def t40360 : CertTree := (.dual 5 [(1,p 0x2679a314824418818c2),(1,p 0x79a294a)] [])
theorem t40360_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,0,6,5,8,2] [] [] t40360 = true := by
  decide +kernel
def t40359 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40359_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,8,6,5,0,2] [] [] t40359 = true := by
  decide +kernel
def t40358 : CertTree := (.branch false t74995 [(2,t74996),(4,t74997),(6,t74998),(9,t74999)])
theorem t40358_ok : checkTreeNode 12 85 9 [3,1,0,7,0,8,0,6,5,0,2] [] [] t40358 = true := by
  dsimp only [t40358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74995_ok,t74996_ok,t74997_ok,t74998_ok,t74999_ok]
  decide +kernel
def t40357 : CertTree := (.branch false t74990 [(2,t74991),(5,t74992),(6,t74993),(9,t74994)])
theorem t40357_ok : checkTreeNode 12 85 9 [3,1,0,7,8,0,0,6,5,0,2] [] [] t40357 = true := by
  dsimp only [t40357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74990_ok,t74991_ok,t74992_ok,t74993_ok,t74994_ok]
  decide +kernel
def t40356 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t40356_ok : checkTreeNode 12 85 9 [3,1,8,7,0,0,0,6,5,0,2] [] [] t40356 = true := by
  decide +kernel
def t40355 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t40355_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,0,6,5,0,2] [8] [] t40355 = true := by
  decide +kernel
def t40354 : CertTree := (.conflictDup 6 8 8 11)
theorem t40354_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,8,5,7,2] [] [] t40354 = true := by
  decide +kernel
def t40353 : CertTree := (.conflictDup 5 7 8 11)
theorem t40353_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,6,0,5,7,2] [] [] t40353 = true := by
  decide +kernel
def t40352 : CertTree := (.advance 9 11 t74989)
theorem t40352_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,6,0,5,7,2] [] [] t40352 = true := by
  dsimp only [t40352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74989_ok]
  decide +kernel
def t40351 : CertTree := (.advance 9 11 t74988)
theorem t40351_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,6,0,5,7,2] [] [] t40351 = true := by
  dsimp only [t40351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74988_ok]
  decide +kernel
def t40350 : CertTree := (.conflictDup 1 3 9 11)
theorem t40350_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,6,0,5,7,2] [] [] t40350 = true := by
  decide +kernel
def t40349 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t40349_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,0,5,7,2] [8] [] t40349 = true := by
  decide +kernel
def t40348 : CertTree := (.conflictDup 5 7 8 10)
theorem t40348_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,6,0,5,8,2] [] [] t40348 = true := by
  decide +kernel
def t40347 : CertTree := (.conflictDup 5 7 7 9)
theorem t40347_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,6,8,5,0,2] [] [] t40347 = true := by
  decide +kernel
def t40346 : CertTree := (.branch false t74983 [(2,t74984),(3,t74985),(7,t74986),(9,t74987)])
theorem t40346_ok : checkTreeNode 12 85 9 [3,1,0,0,8,7,6,0,5,0,2] [] [] t40346 = true := by
  dsimp only [t40346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74983_ok,t74984_ok,t74985_ok,t74986_ok,t74987_ok]
  decide +kernel
def t40345 : CertTree := (.branch false t74978 [(2,t74979),(4,t74980),(7,t74981),(9,t74982)])
theorem t40345_ok : checkTreeNode 12 85 9 [3,1,0,8,0,7,6,0,5,0,2] [] [] t40345 = true := by
  dsimp only [t40345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74978_ok,t74979_ok,t74980_ok,t74981_ok,t74982_ok]
  decide +kernel
def t40344 : CertTree := (.dual 16 [(1,p 0x172d49264a0e21061e58841842082102),(2,p 0xb96a49325071e58841842082102),(1,p 0xb96a49321071a2108),(2,p 0x294a)] [])
theorem t40344_ok : checkTreeNode 12 85 9 [3,1,8,0,0,7,6,0,5,0,2] [] [] t40344 = true := by
  decide +kernel
def t40343 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40343_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,6,0,5,0,2] [8] [] t40343 = true := by
  decide +kernel
def t40342 : CertTree := (.branch false t74973 [(2,t74974),(3,t74975),(5,t74976),(7,t74977)])
theorem t40342_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,6,0,5,8,2] [] [] t40342 = true := by
  dsimp only [t40342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74973_ok,t74974_ok,t74975_ok,t74976_ok,t74977_ok]
  decide +kernel
def t40341 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40341_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,6,8,5,0,2] [] [] t40341 = true := by
  decide +kernel
def t40340 : CertTree := (.branch false t74968 [(2,t74969),(3,t74970),(7,t74971),(9,t74972)])
theorem t40340_ok : checkTreeNode 12 85 9 [3,1,0,0,7,8,6,0,5,0,2] [] [] t40340 = true := by
  dsimp only [t40340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74968_ok,t74969_ok,t74970_ok,t74971_ok,t74972_ok]
  decide +kernel
def t40339 : CertTree := (.branch false t74963 [(2,t74964),(5,t74965),(7,t74966),(9,t74967)])
theorem t40339_ok : checkTreeNode 12 85 9 [3,1,0,8,7,0,6,0,5,0,2] [] [] t40339 = true := by
  dsimp only [t40339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74963_ok,t74964_ok,t74965_ok,t74966_ok,t74967_ok]
  decide +kernel
def t40338 : CertTree := (.advance 1 3 t74962)
theorem t40338_ok : checkTreeNode 12 85 9 [3,1,8,0,7,0,6,0,5,0,2] [] [] t40338 = true := by
  dsimp only [t40338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74962_ok]
  decide +kernel
def t40337 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40337_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,6,0,5,0,2] [8] [] t40337 = true := by
  decide +kernel
def t40336 : CertTree := (.branch false t74957 [(2,t74958),(4,t74959),(5,t74960),(7,t74961)])
theorem t40336_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,6,0,5,8,2] [] [] t40336 = true := by
  dsimp only [t40336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74957_ok,t74958_ok,t74959_ok,t74960_ok,t74961_ok]
  decide +kernel
def t40335 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40335_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,6,8,5,0,2] [] [] t40335 = true := by
  decide +kernel
def t40334 : CertTree := (.branch false t74952 [(2,t74953),(4,t74954),(7,t74955),(9,t74956)])
theorem t40334_ok : checkTreeNode 12 85 9 [3,1,0,7,0,8,6,0,5,0,2] [] [] t40334 = true := by
  dsimp only [t40334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74952_ok,t74953_ok,t74954_ok,t74955_ok,t74956_ok]
  decide +kernel
def t40333 : CertTree := (.branch false t74947 [(2,t74948),(5,t74949),(7,t74950),(9,t74951)])
theorem t40333_ok : checkTreeNode 12 85 9 [3,1,0,7,8,0,6,0,5,0,2] [] [] t40333 = true := by
  dsimp only [t40333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74947_ok,t74948_ok,t74949_ok,t74950_ok,t74951_ok]
  decide +kernel
def t40332 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t40332_ok : checkTreeNode 12 85 9 [3,1,8,7,0,0,6,0,5,0,2] [] [] t40332 = true := by
  decide +kernel
def t40331 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t40331_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,6,0,5,0,2] [8] [] t40331 = true := by
  decide +kernel
def t19853 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19853_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,6,5,7,2] [] [] t19853 = true := by
  decide +kernel
def t19852 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19852_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,7,6,5,0,2] [] [] t19852 = true := by
  decide +kernel
def t19851 : CertTree := (.branch false t40367 [(2,t40368),(3,t40369),(4,t40370),(6,t40371),(9,t40372)])
theorem t19851_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,0,6,5,0,2] [] [] t19851 = true := by
  dsimp only [t19851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40367_ok,t40368_ok,t40369_ok,t40370_ok,t40371_ok,t40372_ok]
  decide +kernel
def t19850 : CertTree := (.branch false t40361 [(2,t40362),(3,t40363),(5,t40364),(6,t40365),(9,t40366)])
theorem t19850_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,0,6,5,0,2] [] [] t19850 = true := by
  dsimp only [t19850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40361_ok,t40362_ok,t40363_ok,t40364_ok,t40365_ok,t40366_ok]
  decide +kernel
def t19849 : CertTree := (.branch false t40355 [(2,t40356),(4,t40357),(5,t40358),(6,t40359),(9,t40360)])
theorem t19849_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,0,6,5,0,2] [] [] t19849 = true := by
  dsimp only [t19849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40355_ok,t40356_ok,t40357_ok,t40358_ok,t40359_ok,t40360_ok]
  decide +kernel
def t19848 : CertTree := (.conflictDup 0 3 7 9)
theorem t19848_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,0,6,5,0,2] [] [] t19848 = true := by
  decide +kernel
def t19847 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t19847_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,6,5,0,2] [7] [] t19847 = true := by
  decide +kernel
def t19846 : CertTree := (.branch false t40349 [(2,t40350),(3,t40351),(4,t40352),(5,t40353),(7,t40354)])
theorem t19846_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,6,0,5,7,2] [] [] t19846 = true := by
  dsimp only [t19846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40349_ok,t40350_ok,t40351_ok,t40352_ok,t40353_ok,t40354_ok]
  decide +kernel
def t19845 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19845_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,6,7,5,0,2] [] [] t19845 = true := by
  decide +kernel
def t19844 : CertTree := (.branch false t40343 [(2,t40344),(3,t40345),(4,t40346),(7,t40347),(9,t40348)])
theorem t19844_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,6,0,5,0,2] [] [] t19844 = true := by
  dsimp only [t19844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40343_ok,t40344_ok,t40345_ok,t40346_ok,t40347_ok,t40348_ok]
  decide +kernel
def t19843 : CertTree := (.branch false t40337 [(2,t40338),(3,t40339),(5,t40340),(7,t40341),(9,t40342)])
theorem t19843_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,6,0,5,0,2] [] [] t19843 = true := by
  dsimp only [t19843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40337_ok,t40338_ok,t40339_ok,t40340_ok,t40341_ok,t40342_ok]
  decide +kernel
def t19842 : CertTree := (.branch false t40331 [(2,t40332),(4,t40333),(5,t40334),(7,t40335),(9,t40336)])
theorem t19842_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,6,0,5,0,2] [] [] t19842 = true := by
  dsimp only [t19842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40331_ok,t40332_ok,t40333_ok,t40334_ok,t40335_ok,t40336_ok]
  decide +kernel
def t19841 : CertTree := (.dual 16 [(1,p 0x2e5a924c941c89e58841842082102),(2,p 0x2e5a924c941c79e58841842082102),(1,p 0x2e5a924c841c79a2108),(2,p 0x294a)] [])
theorem t19841_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,6,0,5,0,2] [] [] t19841 = true := by
  decide +kernel
def t19840 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t19840_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,6,0,5,0,2] [7] [] t19840 = true := by
  decide +kernel
def t9095 : CertTree := (.branch false t19847 [(2,t19848),(3,t19849),(4,t19850),(5,t19851),(6,t19852),(9,t19853)])
theorem t9095_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,6,5,0,2] [] [] t9095 = true := by
  dsimp only [t9095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19847_ok,t19848_ok,t19849_ok,t19850_ok,t19851_ok,t19852_ok,t19853_ok]
  decide +kernel
def t9094 : CertTree := (.branch false t19840 [(2,t19841),(3,t19842),(4,t19843),(5,t19844),(7,t19845),(9,t19846)])
theorem t9094_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,6,0,5,0,2] [] [] t9094 = true := by
  dsimp only [t9094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19840_ok,t19841_ok,t19842_ok,t19843_ok,t19844_ok,t19845_ok,t19846_ok]
  decide +kernel
end Pure12L85
