import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228074 : CertTree := (.conflictDup 1 3 7 10)
theorem t228074_ok : checkTreeNode 11 72 16 [2,3,15,1,10,9,7,6,8,4] [] [] t228074 = true := by
  decide +kernel
def t228073 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228073_ok : checkTreeNode 11 72 16 [2,3,0,1,10,9,7,6,8,4] [15] [] t228073 = true := by
  decide +kernel
def t225025 : CertTree := (.conflictDup 1 3 7 10)
theorem t225025_ok : checkTreeNode 11 72 15 [2,3,14,1,8,12,11,7,6,4] [] [] t225025 = true := by
  decide +kernel
def t225024 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t225024_ok : checkTreeNode 11 72 15 [2,3,0,1,8,12,11,7,6,4] [14] [] t225024 = true := by
  decide +kernel
def t225023 : CertTree := (.conflictDup 1 3 7 10)
theorem t225023_ok : checkTreeNode 11 72 15 [2,3,14,1,8,12,10,6,7,4] [] [] t225023 = true := by
  decide +kernel
def t225022 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t225022_ok : checkTreeNode 11 72 15 [2,3,0,1,8,12,10,6,7,4] [14] [] t225022 = true := by
  decide +kernel
def t225021 : CertTree := (.branch false t228073 [(2,t228074)])
theorem t225021_ok : checkTreeNode 11 72 15 [2,3,0,1,10,9,7,6,8,4] [] [] t225021 = true := by
  dsimp only [t225021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228073_ok,t228074_ok]
  decide +kernel
def t218238 : CertTree := (.branch false t225024 [(2,t225025)])
theorem t218238_ok : checkTreeNode 11 72 14 [2,3,0,1,8,12,11,7,6,4] [] [] t218238 = true := by
  dsimp only [t218238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225024_ok,t225025_ok]
  decide +kernel
def t218237 : CertTree := (.conflictDup 1 4 7 9)
theorem t218237_ok : checkTreeNode 11 72 14 [2,3,13,1,8,7,12,11,6,4] [] [] t218237 = true := by
  decide +kernel
def t218236 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218236_ok : checkTreeNode 11 72 14 [2,3,0,1,8,7,12,11,6,4] [13] [] t218236 = true := by
  decide +kernel
def t218235 : CertTree := (.conflictDup 0 3 7 9)
theorem t218235_ok : checkTreeNode 11 72 14 [2,3,13,1,7,9,11,12,6,4] [] [] t218235 = true := by
  decide +kernel
def t218234 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218234_ok : checkTreeNode 11 72 14 [2,3,0,1,7,9,11,12,6,4] [13] [] t218234 = true := by
  decide +kernel
def t218233 : CertTree := (.branch false t225022 [(2,t225023)])
theorem t218233_ok : checkTreeNode 11 72 14 [2,3,0,1,8,12,10,6,7,4] [] [] t218233 = true := by
  dsimp only [t218233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225022_ok,t225023_ok]
  decide +kernel
def t218232 : CertTree := (.advance 7 9 t225021)
theorem t218232_ok : checkTreeNode 11 72 14 [2,3,0,1,10,9,7,6,8,4] [] [] t218232 = true := by
  dsimp only [t218232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225021_ok]
  decide +kernel
def t204030 : CertTree := (.advance 7 9 t218238)
theorem t204030_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,11,7,6,4] [] [] t204030 = true := by
  dsimp only [t204030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218238_ok]
  decide +kernel
def t204029 : CertTree := (.conflictDup 0 3 7 10)
theorem t204029_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,11,7,6,4] [] [] t204029 = true := by
  decide +kernel
def t204028 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204028_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,11,7,6,4] [12] [] t204028 = true := by
  decide +kernel
def t204027 : CertTree := (.conflictDup 4 6 6 8)
theorem t204027_ok : checkTreeNode 11 72 13 [2,3,0,1,8,11,12,7,6,4] [] [] t204027 = true := by
  decide +kernel
def t204026 : CertTree := (.conflictDup 0 3 7 10)
theorem t204026_ok : checkTreeNode 11 72 13 [2,3,12,1,8,11,0,7,6,4] [] [] t204026 = true := by
  decide +kernel
def t204025 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t204025_ok : checkTreeNode 11 72 13 [2,3,0,1,8,11,0,7,6,4] [12] [] t204025 = true := by
  decide +kernel
def t204024 : CertTree := (.conflictDup 3 6 7 10)
theorem t204024_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,7,11,6,4] [] [] t204024 = true := by
  decide +kernel
def t204023 : CertTree := (.conflictDup 2 5 7 10)
theorem t204023_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,7,11,6,4] [] [] t204023 = true := by
  decide +kernel
def t204022 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204022_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,7,11,6,4] [12] [] t204022 = true := by
  decide +kernel
def t204021 : CertTree := (.conflictDup 5 7 7 9)
theorem t204021_ok : checkTreeNode 11 72 13 [2,3,0,1,8,11,7,12,6,4] [] [] t204021 = true := by
  decide +kernel
def t204020 : CertTree := (.conflictDup 0 4 5 7)
theorem t204020_ok : checkTreeNode 11 72 13 [2,3,12,1,8,11,7,0,6,4] [] [] t204020 = true := by
  decide +kernel
def t204019 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204019_ok : checkTreeNode 11 72 13 [2,3,0,1,8,11,7,0,6,4] [12] [] t204019 = true := by
  decide +kernel
def t204018 : CertTree := (.branch false t218236 [(2,t218237)])
theorem t204018_ok : checkTreeNode 11 72 13 [2,3,0,1,8,7,12,11,6,4] [] [] t204018 = true := by
  dsimp only [t204018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218236_ok,t218237_ok]
  decide +kernel
def t204017 : CertTree := (.conflictDup 2 5 7 10)
theorem t204017_ok : checkTreeNode 11 72 13 [2,3,12,1,8,7,0,11,6,4] [] [] t204017 = true := by
  decide +kernel
def t204016 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t204016_ok : checkTreeNode 11 72 13 [2,3,0,1,8,7,0,11,6,4] [12] [] t204016 = true := by
  decide +kernel
def t204015 : CertTree := (.conflictDup 5 7 7 9)
theorem t204015_ok : checkTreeNode 11 72 13 [2,3,0,1,8,7,11,12,6,4] [] [] t204015 = true := by
  decide +kernel
def t204014 : CertTree := (.conflictDup 0 4 5 7)
theorem t204014_ok : checkTreeNode 11 72 13 [2,3,12,1,8,7,11,0,6,4] [] [] t204014 = true := by
  decide +kernel
def t204013 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204013_ok : checkTreeNode 11 72 13 [2,3,0,1,8,7,11,0,6,4] [12] [] t204013 = true := by
  decide +kernel
def t204012 : CertTree := (.conflictDup 4 6 7 10)
theorem t204012_ok : checkTreeNode 11 72 13 [2,3,0,1,7,12,11,9,6,4] [] [] t204012 = true := by
  decide +kernel
def t204011 : CertTree := (.conflictDup 1 3 7 9)
theorem t204011_ok : checkTreeNode 11 72 13 [2,3,12,1,7,0,11,9,6,4] [] [] t204011 = true := by
  decide +kernel
def t204010 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204010_ok : checkTreeNode 11 72 13 [2,3,0,1,7,0,11,9,6,4] [12] [] t204010 = true := by
  decide +kernel
def t204009 : CertTree := (.conflictDup 5 7 7 10)
theorem t204009_ok : checkTreeNode 11 72 13 [2,3,0,1,7,12,9,11,6,4] [] [] t204009 = true := by
  decide +kernel
def t204008 : CertTree := (.conflictDup 0 3 7 9)
theorem t204008_ok : checkTreeNode 11 72 13 [2,3,12,1,7,0,9,11,6,4] [] [] t204008 = true := by
  decide +kernel
def t204007 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204007_ok : checkTreeNode 11 72 13 [2,3,0,1,7,0,9,11,6,4] [12] [] t204007 = true := by
  decide +kernel
def t204006 : CertTree := (.conflictDup 4 6 7 9)
theorem t204006_ok : checkTreeNode 11 72 13 [2,3,0,1,7,11,9,12,6,4] [] [] t204006 = true := by
  decide +kernel
def t204005 : CertTree := (.conflictDup 2 5 5 7)
theorem t204005_ok : checkTreeNode 11 72 13 [2,3,12,1,7,11,9,0,6,4] [] [] t204005 = true := by
  decide +kernel
def t204004 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204004_ok : checkTreeNode 11 72 13 [2,3,0,1,7,11,9,0,6,4] [12] [] t204004 = true := by
  decide +kernel
def t204003 : CertTree := (.branch false t218234 [(2,t218235)])
theorem t204003_ok : checkTreeNode 11 72 13 [2,3,0,1,7,9,11,12,6,4] [] [] t204003 = true := by
  dsimp only [t204003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218234_ok,t218235_ok]
  decide +kernel
def t204002 : CertTree := (.conflictDup 2 5 5 7)
theorem t204002_ok : checkTreeNode 11 72 13 [2,3,12,1,7,9,11,0,6,4] [] [] t204002 = true := by
  decide +kernel
def t204001 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204001_ok : checkTreeNode 11 72 13 [2,3,0,1,7,9,11,0,6,4] [12] [] t204001 = true := by
  decide +kernel
def t204000 : CertTree := (.conflictDup 4 6 6 9)
theorem t204000_ok : checkTreeNode 11 72 13 [2,3,0,1,9,12,8,6,7,4] [] [] t204000 = true := by
  decide +kernel
def t203999 : CertTree := (.conflictDup 0 3 7 10)
theorem t203999_ok : checkTreeNode 11 72 13 [2,3,12,1,9,0,8,6,7,4] [] [] t203999 = true := by
  decide +kernel
def t203998 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t203998_ok : checkTreeNode 11 72 13 [2,3,0,1,9,0,8,6,7,4] [12] [] t203998 = true := by
  decide +kernel
def t203997 : CertTree := (.advance 7 9 t218233)
theorem t203997_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,10,6,7,4] [] [] t203997 = true := by
  dsimp only [t203997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218233_ok]
  decide +kernel
def t203996 : CertTree := (.conflictDup 0 3 7 10)
theorem t203996_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,10,6,7,4] [] [] t203996 = true := by
  decide +kernel
def t203995 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t203995_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,10,6,7,4] [12] [] t203995 = true := by
  decide +kernel
def t203994 : CertTree := (.conflictDup 4 6 6 8)
theorem t203994_ok : checkTreeNode 11 72 13 [2,3,0,1,8,10,12,6,7,4] [] [] t203994 = true := by
  decide +kernel
def t203993 : CertTree := (.conflictDup 0 3 7 10)
theorem t203993_ok : checkTreeNode 11 72 13 [2,3,12,1,8,10,0,6,7,4] [] [] t203993 = true := by
  decide +kernel
def t203992 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t203992_ok : checkTreeNode 11 72 13 [2,3,0,1,8,10,0,6,7,4] [12] [] t203992 = true := by
  decide +kernel
def t203991 : CertTree := (.advance 6 8 t218232)
theorem t203991_ok : checkTreeNode 11 72 13 [2,3,0,1,10,9,7,6,8,4] [] [] t203991 = true := by
  dsimp only [t203991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218232_ok]
  decide +kernel
def t178399 : CertTree := (.branch false t204028 [(2,t204029),(5,t204030)])
theorem t178399_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,11,7,6,4] [] [] t178399 = true := by
  dsimp only [t178399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204028_ok,t204029_ok,t204030_ok]
  decide +kernel
def t178398 : CertTree := (.branch false t204025 [(2,t204026),(6,t204027)])
theorem t178398_ok : checkTreeNode 11 72 12 [2,3,0,1,8,11,0,7,6,4] [] [] t178398 = true := by
  dsimp only [t178398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204025_ok,t204026_ok,t204027_ok]
  decide +kernel
def t178397 : CertTree := (.conflictDup 0 4 7 10)
theorem t178397_ok : checkTreeNode 11 72 12 [2,3,11,1,8,0,0,7,6,4] [] [] t178397 = true := by
  decide +kernel
def t178396 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t178396_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,0,7,6,4] [11] [] t178396 = true := by
  decide +kernel
def t178395 : CertTree := (.conflictDup 3 6 6 9)
theorem t178395_ok : checkTreeNode 11 72 12 [2,3,0,1,11,9,7,8,6,4] [] [] t178395 = true := by
  decide +kernel
def t178394 : CertTree := (.conflictDup 1 3 7 9)
theorem t178394_ok : checkTreeNode 11 72 12 [2,3,11,1,0,9,7,8,6,4] [] [] t178394 = true := by
  decide +kernel
def t178393 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178393_ok : checkTreeNode 11 72 12 [2,3,0,1,0,9,7,8,6,4] [11] [] t178393 = true := by
  decide +kernel
def t178392 : CertTree := (.branch false t204022 [(2,t204023),(5,t204024)])
theorem t178392_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,7,11,6,4] [] [] t178392 = true := by
  dsimp only [t178392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204022_ok,t204023_ok,t204024_ok]
  decide +kernel
def t178391 : CertTree := (.branch false t204019 [(2,t204020),(7,t204021)])
theorem t178391_ok : checkTreeNode 11 72 12 [2,3,0,1,8,11,7,0,6,4] [] [] t178391 = true := by
  dsimp only [t178391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204019_ok,t204020_ok,t204021_ok]
  decide +kernel
def t178390 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178390_ok : checkTreeNode 11 72 12 [2,3,11,1,8,0,7,0,6,4] [] [] t178390 = true := by
  decide +kernel
def t178389 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178389_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,7,0,6,4] [11] [] t178389 = true := by
  decide +kernel
def t178388 : CertTree := (.conflictDup 4 6 7 10)
theorem t178388_ok : checkTreeNode 11 72 12 [2,3,0,1,11,7,9,8,6,4] [] [] t178388 = true := by
  decide +kernel
def t178387 : CertTree := (.conflictDup 1 3 7 9)
theorem t178387_ok : checkTreeNode 11 72 12 [2,3,11,1,0,7,9,8,6,4] [] [] t178387 = true := by
  decide +kernel
def t178386 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178386_ok : checkTreeNode 11 72 12 [2,3,0,1,0,7,9,8,6,4] [11] [] t178386 = true := by
  decide +kernel
def t178385 : CertTree := (.branch false t204016 [(2,t204017),(6,t204018)])
theorem t178385_ok : checkTreeNode 11 72 12 [2,3,0,1,8,7,0,11,6,4] [] [] t178385 = true := by
  dsimp only [t178385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204016_ok,t204017_ok,t204018_ok]
  decide +kernel
def t178384 : CertTree := (.branch false t204013 [(2,t204014),(7,t204015)])
theorem t178384_ok : checkTreeNode 11 72 12 [2,3,0,1,8,7,11,0,6,4] [] [] t178384 = true := by
  dsimp only [t178384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204013_ok,t204014_ok,t204015_ok]
  decide +kernel
def t178383 : CertTree := (.conflictDup 1 4 4 6)
theorem t178383_ok : checkTreeNode 11 72 12 [2,3,11,1,8,7,0,0,6,4] [] [] t178383 = true := by
  decide +kernel
def t178382 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t178382_ok : checkTreeNode 11 72 12 [2,3,0,1,8,7,0,0,6,4] [11] [] t178382 = true := by
  decide +kernel
def t178381 : CertTree := (.branch false t204010 [(2,t204011),(5,t204012)])
theorem t178381_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,11,9,6,4] [] [] t178381 = true := by
  dsimp only [t178381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204010_ok,t204011_ok,t204012_ok]
  decide +kernel
def t178380 : CertTree := (.conflictDup 3 6 7 10)
theorem t178380_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,0,9,6,4] [] [] t178380 = true := by
  decide +kernel
def t178379 : CertTree := (.conflictDup 2 5 7 10)
theorem t178379_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,0,9,6,4] [] [] t178379 = true := by
  decide +kernel
def t178378 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t178378_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,0,9,6,4] [11] [] t178378 = true := by
  decide +kernel
def t178377 : CertTree := (.branch false t204007 [(2,t204008),(5,t204009)])
theorem t178377_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,9,11,6,4] [] [] t178377 = true := by
  dsimp only [t178377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204007_ok,t204008_ok,t204009_ok]
  decide +kernel
def t178376 : CertTree := (.branch false t204004 [(2,t204005),(7,t204006)])
theorem t178376_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,9,0,6,4] [] [] t178376 = true := by
  dsimp only [t178376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204004_ok,t204005_ok,t204006_ok]
  decide +kernel
def t178375 : CertTree := (.dual 5 [(1,p 0x1525071e318a)] [])
theorem t178375_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,9,0,6,4] [] [] t178375 = true := by
  decide +kernel
def t178374 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178374_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,9,0,6,4] [11] [] t178374 = true := by
  decide +kernel
def t178373 : CertTree := (.conflictDup 3 6 7 9)
theorem t178373_ok : checkTreeNode 11 72 12 [2,3,0,1,7,9,0,11,6,4] [] [] t178373 = true := by
  decide +kernel
def t178372 : CertTree := (.branch false t204001 [(2,t204002),(7,t204003)])
theorem t178372_ok : checkTreeNode 11 72 12 [2,3,0,1,7,9,11,0,6,4] [] [] t178372 = true := by
  dsimp only [t178372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204001_ok,t204002_ok,t204003_ok]
  decide +kernel
def t178371 : CertTree := (.conflictDup 0 3 4 6)
theorem t178371_ok : checkTreeNode 11 72 12 [2,3,11,1,7,9,0,0,6,4] [] [] t178371 = true := by
  decide +kernel
def t178370 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t178370_ok : checkTreeNode 11 72 12 [2,3,0,1,7,9,0,0,6,4] [11] [] t178370 = true := by
  decide +kernel
def t178369 : CertTree := (.branch false t203998 [(2,t203999),(5,t204000)])
theorem t178369_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,8,6,7,4] [] [] t178369 = true := by
  dsimp only [t178369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203998_ok,t203999_ok,t204000_ok]
  decide +kernel
def t178368 : CertTree := (.branch false t203995 [(2,t203996),(5,t203997)])
theorem t178368_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,10,6,7,4] [] [] t178368 = true := by
  dsimp only [t178368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203995_ok,t203996_ok,t203997_ok]
  decide +kernel
def t178367 : CertTree := (.branch false t203992 [(2,t203993),(6,t203994)])
theorem t178367_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,0,6,7,4] [] [] t178367 = true := by
  dsimp only [t178367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203992_ok,t203993_ok,t203994_ok]
  decide +kernel
def t178366 : CertTree := (.advance 8 10 t203991)
theorem t178366_ok : checkTreeNode 11 72 12 [2,3,0,1,10,9,7,6,8,4] [] [] t178366 = true := by
  dsimp only [t178366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203991_ok]
  decide +kernel
def t178365 : CertTree := (.conflictDup 5 7 7 10)
theorem t178365_ok : checkTreeNode 11 72 12 [2,3,0,1,9,11,7,6,8,4] [] [] t178365 = true := by
  decide +kernel
def t178364 : CertTree := (.conflictDup 2 4 8 10)
theorem t178364_ok : checkTreeNode 11 72 12 [2,3,11,1,9,0,7,6,8,4] [] [] t178364 = true := by
  decide +kernel
def t178363 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178363_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,7,6,8,4] [11] [] t178363 = true := by
  decide +kernel
def t178362 : CertTree := (.conflictDup 5 7 8 10)
theorem t178362_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,7,6,11,4] [] [] t178362 = true := by
  decide +kernel
def t178361 : CertTree := (.conflictDup 2 5 5 8)
theorem t178361_ok : checkTreeNode 11 72 12 [2,3,11,1,9,8,7,6,0,4] [] [] t178361 = true := by
  decide +kernel
def t178360 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178360_ok : checkTreeNode 11 72 12 [2,3,0,1,9,8,7,6,0,4] [11] [] t178360 = true := by
  decide +kernel
def t178359 : CertTree := (.conflictDup 3 6 7 10)
theorem t178359_ok : checkTreeNode 11 72 12 [2,3,0,1,8,11,7,6,10,4] [] [] t178359 = true := by
  decide +kernel
def t178358 : CertTree := (.conflictDup 1 3 8 10)
theorem t178358_ok : checkTreeNode 11 72 12 [2,3,11,1,8,0,7,6,10,4] [] [] t178358 = true := by
  decide +kernel
def t178357 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178357_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,7,6,10,4] [11] [] t178357 = true := by
  decide +kernel
def t178356 : CertTree := (.conflictDup 5 7 7 9)
theorem t178356_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,7,6,11,4] [] [] t178356 = true := by
  decide +kernel
def t178355 : CertTree := (.conflictDup 1 5 5 8)
theorem t178355_ok : checkTreeNode 11 72 12 [2,3,11,1,8,10,7,6,0,4] [] [] t178355 = true := by
  decide +kernel
def t178354 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178354_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,7,6,0,4] [11] [] t178354 = true := by
  decide +kernel
def t178353 : CertTree := (.conflictDup 5 7 7 10)
theorem t178353_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,11,6,8,4] [] [] t178353 = true := by
  decide +kernel
def t178352 : CertTree := (.conflictDup 2 4 8 10)
theorem t178352_ok : checkTreeNode 11 72 12 [2,3,11,1,9,7,0,6,8,4] [] [] t178352 = true := by
  decide +kernel
def t178351 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t178351_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,0,6,8,4] [11] [] t178351 = true := by
  decide +kernel
def t178350 : CertTree := (.conflictDup 5 7 8 10)
theorem t178350_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,8,6,11,4] [] [] t178350 = true := by
  decide +kernel
def t178349 : CertTree := (.conflictDup 1 3 6 8)
theorem t178349_ok : checkTreeNode 11 72 12 [2,3,11,1,9,7,8,6,0,4] [] [] t178349 = true := by
  decide +kernel
def t178348 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178348_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,8,6,0,4] [11] [] t178348 = true := by
  decide +kernel
def t178347 : CertTree := (.conflictDup 3 6 7 10)
theorem t178347_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,10,6,9,4] [] [] t178347 = true := by
  decide +kernel
def t178346 : CertTree := (.conflictDup 2 5 7 10)
theorem t178346_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,10,6,9,4] [] [] t178346 = true := by
  decide +kernel
def t178345 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178345_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,10,6,9,4] [11] [] t178345 = true := by
  decide +kernel
def t178344 : CertTree := (.conflictDup 4 6 6 8)
theorem t178344_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,11,6,9,4] [] [] t178344 = true := by
  decide +kernel
def t178343 : CertTree := (.conflictDup 2 5 7 10)
theorem t178343_ok : checkTreeNode 11 72 12 [2,3,11,1,7,10,0,6,9,4] [] [] t178343 = true := by
  decide +kernel
def t178342 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t178342_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,0,6,9,4] [11] [] t178342 = true := by
  decide +kernel
def t178341 : CertTree := (.conflictDup 5 7 7 10)
theorem t178341_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,9,6,10,4] [] [] t178341 = true := by
  decide +kernel
def t178340 : CertTree := (.conflictDup 1 3 8 10)
theorem t178340_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,9,6,10,4] [] [] t178340 = true := by
  decide +kernel
def t178339 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178339_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,9,6,10,4] [11] [] t178339 = true := by
  decide +kernel
def t178338 : CertTree := (.conflictDup 6 8 8 10)
theorem t178338_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,9,6,11,4] [] [] t178338 = true := by
  decide +kernel
def t178337 : CertTree := (.conflictDup 1 4 6 8)
theorem t178337_ok : checkTreeNode 11 72 12 [2,3,11,1,7,10,9,6,0,4] [] [] t178337 = true := by
  decide +kernel
def t178336 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178336_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,9,6,0,4] [11] [] t178336 = true := by
  decide +kernel
def t144485 : CertTree := (.branch false t178396 [(2,t178397),(5,t178398),(6,t178399)])
theorem t144485_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,0,7,6,4] [] [] t144485 = true := by
  dsimp only [t144485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178396_ok,t178397_ok,t178398_ok,t178399_ok]
  decide +kernel
def t144484 : CertTree := (.branch false t178393 [(2,t178394),(4,t178395)])
theorem t144484_ok : checkTreeNode 11 72 11 [2,3,0,1,0,9,7,8,6,4] [] [] t144484 = true := by
  dsimp only [t144484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178393_ok,t178394_ok,t178395_ok]
  decide +kernel
def t144483 : CertTree := (.branch false t178389 [(2,t178390),(5,t178391),(7,t178392)])
theorem t144483_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,7,0,6,4] [] [] t144483 = true := by
  dsimp only [t144483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178389_ok,t178390_ok,t178391_ok,t178392_ok]
  decide +kernel
def t144482 : CertTree := (.branch false t178386 [(2,t178387),(4,t178388)])
theorem t144482_ok : checkTreeNode 11 72 11 [2,3,0,1,0,7,9,8,6,4] [] [] t144482 = true := by
  dsimp only [t144482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178386_ok,t178387_ok,t178388_ok]
  decide +kernel
def t144481 : CertTree := (.branch false t178382 [(2,t178383),(6,t178384),(7,t178385)])
theorem t144481_ok : checkTreeNode 11 72 11 [2,3,0,1,8,7,0,0,6,4] [] [] t144481 = true := by
  dsimp only [t144481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178382_ok,t178383_ok,t178384_ok,t178385_ok]
  decide +kernel
def t144480 : CertTree := (.branch false t178378 [(2,t178379),(5,t178380),(6,t178381)])
theorem t144480_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,0,9,6,4] [] [] t144480 = true := by
  dsimp only [t144480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178378_ok,t178379_ok,t178380_ok,t178381_ok]
  decide +kernel
def t144479 : CertTree := (.branch false t178374 [(2,t178375),(5,t178376),(7,t178377)])
theorem t144479_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,9,0,6,4] [] [] t144479 = true := by
  dsimp only [t144479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178374_ok,t178375_ok,t178376_ok,t178377_ok]
  decide +kernel
def t144478 : CertTree := (.branch false t178370 [(2,t178371),(6,t178372),(7,t178373)])
theorem t144478_ok : checkTreeNode 11 72 11 [2,3,0,1,7,9,0,0,6,4] [] [] t144478 = true := by
  dsimp only [t144478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178370_ok,t178371_ok,t178372_ok,t178373_ok]
  decide +kernel
def t144477 : CertTree := (.advance 8 10 t178369)
theorem t144477_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,8,6,7,4] [] [] t144477 = true := by
  dsimp only [t144477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178369_ok]
  decide +kernel
def t144476 : CertTree := (.advance 8 10 t178368)
theorem t144476_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,10,6,7,4] [] [] t144476 = true := by
  dsimp only [t144476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178368_ok]
  decide +kernel
def t144475 : CertTree := (.advance 8 10 t178367)
theorem t144475_ok : checkTreeNode 11 72 11 [2,3,0,1,8,10,0,6,7,4] [] [] t144475 = true := by
  dsimp only [t144475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178367_ok]
  decide +kernel
def t144474 : CertTree := (.conflictDup 2 4 8 10)
theorem t144474_ok : checkTreeNode 11 72 11 [2,3,10,1,8,0,0,6,7,4] [] [] t144474 = true := by
  decide +kernel
def t144473 : CertTree := (.dual 10004 [(78,p 0x15549314498834618828c2),(310,p 0x154c731431882c418820c2),(620,p 0x154c631431882c418820c2),(310,p 0x1544631431882c418820c2),(232,p 0x1e68c628631020c6),(698,p 0x318c)] [])
theorem t144473_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,0,6,7,4] [10] [] t144473 = true := by
  decide +kernel
def t144472 : CertTree := (.advance 3 5 t178366)
theorem t144472_ok : checkTreeNode 11 72 11 [2,3,0,1,10,9,7,6,8,4] [] [] t144472 = true := by
  dsimp only [t144472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178366_ok]
  decide +kernel
def t144471 : CertTree := (.conflictDup 1 4 7 9)
theorem t144471_ok : checkTreeNode 11 72 11 [2,3,10,1,0,9,7,6,8,4] [] [] t144471 = true := by
  decide +kernel
def t144470 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144470_ok : checkTreeNode 11 72 11 [2,3,0,1,0,9,7,6,8,4] [10] [] t144470 = true := by
  decide +kernel
def t144469 : CertTree := (.branch false t178363 [(2,t178364),(5,t178365)])
theorem t144469_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,7,6,8,4] [] [] t144469 = true := by
  dsimp only [t144469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178363_ok,t178364_ok,t178365_ok]
  decide +kernel
def t144468 : CertTree := (.branch false t178360 [(2,t178361),(8,t178362)])
theorem t144468_ok : checkTreeNode 11 72 11 [2,3,0,1,9,8,7,6,0,4] [] [] t144468 = true := by
  dsimp only [t144468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178360_ok,t178361_ok,t178362_ok]
  decide +kernel
def t144467 : CertTree := (.branch false t178357 [(2,t178358),(5,t178359)])
theorem t144467_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,7,6,10,4] [] [] t144467 = true := by
  dsimp only [t144467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178357_ok,t178358_ok,t178359_ok]
  decide +kernel
def t144466 : CertTree := (.branch false t178354 [(2,t178355),(8,t178356)])
theorem t144466_ok : checkTreeNode 11 72 11 [2,3,0,1,8,10,7,6,0,4] [] [] t144466 = true := by
  dsimp only [t144466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178354_ok,t178355_ok,t178356_ok]
  decide +kernel
def t144465 : CertTree := (.conflictDup 1 3 6 8)
theorem t144465_ok : checkTreeNode 11 72 11 [2,3,10,1,8,0,7,6,0,4] [] [] t144465 = true := by
  decide +kernel
def t144464 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t144464_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,7,6,0,4] [10] [] t144464 = true := by
  decide +kernel
def t144463 : CertTree := (.conflictDup 3 6 7 10)
theorem t144463_ok : checkTreeNode 11 72 11 [2,3,0,1,10,7,9,6,8,4] [] [] t144463 = true := by
  decide +kernel
def t144462 : CertTree := (.conflictDup 1 4 7 9)
theorem t144462_ok : checkTreeNode 11 72 11 [2,3,10,1,0,7,9,6,8,4] [] [] t144462 = true := by
  decide +kernel
def t144461 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144461_ok : checkTreeNode 11 72 11 [2,3,0,1,0,7,9,6,8,4] [10] [] t144461 = true := by
  decide +kernel
def t144460 : CertTree := (.branch false t178351 [(2,t178352),(6,t178353)])
theorem t144460_ok : checkTreeNode 11 72 11 [2,3,0,1,9,7,0,6,8,4] [] [] t144460 = true := by
  dsimp only [t144460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178351_ok,t178352_ok,t178353_ok]
  decide +kernel
def t144459 : CertTree := (.branch false t178348 [(2,t178349),(8,t178350)])
theorem t144459_ok : checkTreeNode 11 72 11 [2,3,0,1,9,7,8,6,0,4] [] [] t144459 = true := by
  dsimp only [t144459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178348_ok,t178349_ok,t178350_ok]
  decide +kernel
def t144458 : CertTree := (.conflictDup 3 6 7 9)
theorem t144458_ok : checkTreeNode 11 72 11 [2,3,0,1,8,7,0,6,10,4] [] [] t144458 = true := by
  decide +kernel
def t144457 : CertTree := (.conflictDup 3 6 6 8)
theorem t144457_ok : checkTreeNode 11 72 11 [2,3,0,1,8,7,10,6,0,4] [] [] t144457 = true := by
  decide +kernel
def t144456 : CertTree := (.conflictDup 0 3 4 6)
theorem t144456_ok : checkTreeNode 11 72 11 [2,3,10,1,8,7,0,6,0,4] [] [] t144456 = true := by
  decide +kernel
def t144455 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144455_ok : checkTreeNode 11 72 11 [2,3,0,1,8,7,0,6,0,4] [10] [] t144455 = true := by
  decide +kernel
def t144454 : CertTree := (.branch false t178345 [(2,t178346),(5,t178347)])
theorem t144454_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,10,6,9,4] [] [] t144454 = true := by
  dsimp only [t144454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178345_ok,t178346_ok,t178347_ok]
  decide +kernel
def t144453 : CertTree := (.branch false t178342 [(2,t178343),(6,t178344)])
theorem t144453_ok : checkTreeNode 11 72 11 [2,3,0,1,7,10,0,6,9,4] [] [] t144453 = true := by
  dsimp only [t144453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178342_ok,t178343_ok,t178344_ok]
  decide +kernel
def t144452 : CertTree := (.conflictDup 1 3 8 10)
theorem t144452_ok : checkTreeNode 11 72 11 [2,3,10,1,7,0,0,6,9,4] [] [] t144452 = true := by
  decide +kernel
def t144451 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t144451_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,0,6,9,4] [10] [] t144451 = true := by
  decide +kernel
def t144450 : CertTree := (.branch false t178339 [(2,t178340),(5,t178341)])
theorem t144450_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,9,6,10,4] [] [] t144450 = true := by
  dsimp only [t144450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178339_ok,t178340_ok,t178341_ok]
  decide +kernel
def t144449 : CertTree := (.branch false t178336 [(2,t178337),(8,t178338)])
theorem t144449_ok : checkTreeNode 11 72 11 [2,3,0,1,7,10,9,6,0,4] [] [] t144449 = true := by
  dsimp only [t144449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178336_ok,t178337_ok,t178338_ok]
  decide +kernel
def t144448 : CertTree := (.conflictDup 0 3 6 8)
theorem t144448_ok : checkTreeNode 11 72 11 [2,3,10,1,7,0,9,6,0,4] [] [] t144448 = true := by
  decide +kernel
def t144447 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t144447_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,9,6,0,4] [10] [] t144447 = true := by
  decide +kernel
def t144446 : CertTree := (.conflictDup 4 6 7 9)
theorem t144446_ok : checkTreeNode 11 72 11 [2,3,0,1,7,9,0,6,10,4] [] [] t144446 = true := by
  decide +kernel
def t144445 : CertTree := (.conflictDup 4 6 6 8)
theorem t144445_ok : checkTreeNode 11 72 11 [2,3,0,1,7,9,10,6,0,4] [] [] t144445 = true := by
  decide +kernel
def t144444 : CertTree := (.conflictDup 0 4 4 6)
theorem t144444_ok : checkTreeNode 11 72 11 [2,3,10,1,7,9,0,6,0,4] [] [] t144444 = true := by
  decide +kernel
def t144443 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144443_ok : checkTreeNode 11 72 11 [2,3,0,1,7,9,0,6,0,4] [10] [] t144443 = true := by
  decide +kernel
def t105199 : CertTree := (.conflictDup 5 7 7 10)
theorem t105199_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,8,7,6,4] [] [] t105199 = true := by
  decide +kernel
def t105198 : CertTree := (.conflictDup 3 5 8 10)
theorem t105198_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,8,7,6,4] [] [] t105198 = true := by
  decide +kernel
def t105197 : CertTree := (.conflictDup 2 4 8 10)
theorem t105197_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,8,7,6,4] [] [] t105197 = true := by
  decide +kernel
def t105196 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105196_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,8,7,6,4] [9] [] t105196 = true := by
  decide +kernel
def t105195 : CertTree := (.conflictDup 5 7 7 10)
theorem t105195_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,9,7,6,4] [] [] t105195 = true := by
  decide +kernel
def t105194 : CertTree := (.conflictDup 3 5 8 10)
theorem t105194_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,0,7,6,4] [] [] t105194 = true := by
  decide +kernel
def t105193 : CertTree := (.conflictDup 2 4 8 10)
theorem t105193_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,0,7,6,4] [] [] t105193 = true := by
  decide +kernel
def t105192 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t105192_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,0,7,6,4] [9] [] t105192 = true := by
  decide +kernel
def t105191 : CertTree := (.advance 8 10 t144485)
theorem t105191_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,0,7,6,4] [] [] t105191 = true := by
  dsimp only [t105191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144485_ok]
  decide +kernel
def t105190 : CertTree := (.advance 8 10 t144484)
theorem t105190_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,7,8,6,4] [] [] t105190 = true := by
  dsimp only [t105190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144484_ok]
  decide +kernel
def t105189 : CertTree := (.conflictDup 3 5 8 10)
theorem t105189_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,7,8,6,4] [] [] t105189 = true := by
  decide +kernel
def t105188 : CertTree := (.conflictDup 2 4 8 10)
theorem t105188_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,7,8,6,4] [] [] t105188 = true := by
  decide +kernel
def t105187 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105187_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,7,8,6,4] [9] [] t105187 = true := by
  decide +kernel
def t105186 : CertTree := (.conflictDup 5 7 7 9)
theorem t105186_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,7,9,6,4] [] [] t105186 = true := by
  decide +kernel
def t105185 : CertTree := (.conflictDup 3 5 8 10)
theorem t105185_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,7,0,6,4] [] [] t105185 = true := by
  decide +kernel
def t105184 : CertTree := (.conflictDup 2 4 8 10)
theorem t105184_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,7,0,6,4] [] [] t105184 = true := by
  decide +kernel
def t105183 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t105183_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,7,0,6,4] [9] [] t105183 = true := by
  decide +kernel
def t105182 : CertTree := (.advance 8 10 t144483)
theorem t105182_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,7,0,6,4] [] [] t105182 = true := by
  dsimp only [t105182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144483_ok]
  decide +kernel
def t105181 : CertTree := (.advance 8 10 t144482)
theorem t105181_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,9,8,6,4] [] [] t105181 = true := by
  dsimp only [t105181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144482_ok]
  decide +kernel
def t105180 : CertTree := (.conflictDup 3 5 8 10)
theorem t105180_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,0,8,6,4] [] [] t105180 = true := by
  decide +kernel
def t105179 : CertTree := (.conflictDup 2 4 8 10)
theorem t105179_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,0,8,6,4] [] [] t105179 = true := by
  decide +kernel
def t105178 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t105178_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,0,8,6,4] [9] [] t105178 = true := by
  decide +kernel
def t105177 : CertTree := (.conflictDup 5 7 7 9)
theorem t105177_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,8,9,6,4] [] [] t105177 = true := by
  decide +kernel
def t105176 : CertTree := (.conflictDup 3 5 8 10)
theorem t105176_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,8,0,6,4] [] [] t105176 = true := by
  decide +kernel
def t105175 : CertTree := (.conflictDup 2 4 8 10)
theorem t105175_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,8,0,6,4] [] [] t105175 = true := by
  decide +kernel
def t105174 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t105174_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,8,0,6,4] [9] [] t105174 = true := by
  decide +kernel
def t105173 : CertTree := (.advance 8 10 t144481)
theorem t105173_ok : checkTreeNode 11 72 10 [2,3,0,1,8,7,0,0,6,4] [] [] t105173 = true := by
  dsimp only [t105173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144481_ok]
  decide +kernel
def t105172 : CertTree := (.advance 8 10 t144480)
theorem t105172_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,0,9,6,4] [] [] t105172 = true := by
  dsimp only [t105172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144480_ok]
  decide +kernel
def t105171 : CertTree := (.advance 8 10 t144479)
theorem t105171_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,9,0,6,4] [] [] t105171 = true := by
  dsimp only [t105171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144479_ok]
  decide +kernel
def t105170 : CertTree := (.advance 8 10 t144478)
theorem t105170_ok : checkTreeNode 11 72 10 [2,3,0,1,7,9,0,0,6,4] [] [] t105170 = true := by
  dsimp only [t105170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144478_ok]
  decide +kernel
def t105169 : CertTree := (.conflictDup 2 4 8 10)
theorem t105169_ok : checkTreeNode 11 72 10 [2,3,9,1,7,0,0,0,6,4] [] [] t105169 = true := by
  decide +kernel
def t105168 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t105168_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,0,0,6,4] [9] [] t105168 = true := by
  decide +kernel
def t105167 : CertTree := (.conflictDup 5 7 7 10)
theorem t105167_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,8,6,7,4] [] [] t105167 = true := by
  decide +kernel
def t105166 : CertTree := (.advance 3 5 t144477)
theorem t105166_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,8,6,7,4] [] [] t105166 = true := by
  dsimp only [t105166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144477_ok]
  decide +kernel
def t105165 : CertTree := (.conflictDup 1 4 7 9)
theorem t105165_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,8,6,7,4] [] [] t105165 = true := by
  decide +kernel
def t105164 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105164_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,8,6,7,4] [9] [] t105164 = true := by
  decide +kernel
def t105163 : CertTree := (.conflictDup 5 7 7 10)
theorem t105163_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,9,6,7,4] [] [] t105163 = true := by
  decide +kernel
def t105162 : CertTree := (.conflictDup 4 6 7 10)
theorem t105162_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,0,6,7,4] [] [] t105162 = true := by
  decide +kernel
def t105161 : CertTree := (.conflictDup 1 4 7 9)
theorem t105161_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,0,6,7,4] [] [] t105161 = true := by
  decide +kernel
def t105160 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t105160_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,0,6,7,4] [9] [] t105160 = true := by
  decide +kernel
def t105159 : CertTree := (.branch false t144473 [(2,t144474),(5,t144475),(6,t144476)])
theorem t105159_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,0,6,7,4] [] [] t105159 = true := by
  dsimp only [t105159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144473_ok,t144474_ok,t144475_ok,t144476_ok]
  decide +kernel
def t105158 : CertTree := (.branch false t144470 [(2,t144471),(4,t144472)])
theorem t105158_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,7,6,8,4] [] [] t105158 = true := by
  dsimp only [t105158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144470_ok,t144471_ok,t144472_ok]
  decide +kernel
def t105157 : CertTree := (.advance 3 5 t144469)
theorem t105157_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,7,6,8,4] [] [] t105157 = true := by
  dsimp only [t105157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144469_ok]
  decide +kernel
def t105156 : CertTree := (.conflictDup 1 3 8 10)
theorem t105156_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,7,6,8,4] [] [] t105156 = true := by
  decide +kernel
def t105155 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105155_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,7,6,8,4] [9] [] t105155 = true := by
  decide +kernel
def t105154 : CertTree := (.conflictDup 6 8 8 10)
theorem t105154_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,7,6,9,4] [] [] t105154 = true := by
  decide +kernel
def t105153 : CertTree := (.advance 3 5 t144468)
theorem t105153_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,7,6,0,4] [] [] t105153 = true := by
  dsimp only [t105153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144468_ok]
  decide +kernel
def t105152 : CertTree := (.conflictDup 1 4 6 8)
theorem t105152_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,7,6,0,4] [] [] t105152 = true := by
  decide +kernel
def t105151 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105151_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,7,6,0,4] [9] [] t105151 = true := by
  decide +kernel
def t105150 : CertTree := (.branch false t144464 [(2,t144465),(5,t144466),(8,t144467)])
theorem t105150_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,7,6,0,4] [] [] t105150 = true := by
  dsimp only [t105150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144464_ok,t144465_ok,t144466_ok,t144467_ok]
  decide +kernel
def t105149 : CertTree := (.branch false t144461 [(2,t144462),(4,t144463)])
theorem t105149_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,9,6,8,4] [] [] t105149 = true := by
  dsimp only [t105149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144461_ok,t144462_ok,t144463_ok]
  decide +kernel
def t105148 : CertTree := (.advance 3 5 t144460)
theorem t105148_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,0,6,8,4] [] [] t105148 = true := by
  dsimp only [t105148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144460_ok]
  decide +kernel
def t105147 : CertTree := (.conflictDup 1 3 8 10)
theorem t105147_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,0,6,8,4] [] [] t105147 = true := by
  decide +kernel
def t105146 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t105146_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,0,6,8,4] [9] [] t105146 = true := by
  decide +kernel
def t105145 : CertTree := (.conflictDup 5 7 7 9)
theorem t105145_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,8,6,9,4] [] [] t105145 = true := by
  decide +kernel
def t105144 : CertTree := (.advance 3 5 t144459)
theorem t105144_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,8,6,0,4] [] [] t105144 = true := by
  dsimp only [t105144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144459_ok]
  decide +kernel
def t105143 : CertTree := (.conflictDup 0 3 6 8)
theorem t105143_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,8,6,0,4] [] [] t105143 = true := by
  decide +kernel
def t105142 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105142_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,8,6,0,4] [9] [] t105142 = true := by
  decide +kernel
def t105141 : CertTree := (.branch false t144455 [(2,t144456),(6,t144457),(8,t144458)])
theorem t105141_ok : checkTreeNode 11 72 10 [2,3,0,1,8,7,0,6,0,4] [] [] t105141 = true := by
  dsimp only [t105141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144455_ok,t144456_ok,t144457_ok,t144458_ok]
  decide +kernel
def t105140 : CertTree := (.branch false t144451 [(2,t144452),(5,t144453),(6,t144454)])
theorem t105140_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,0,6,9,4] [] [] t105140 = true := by
  dsimp only [t105140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144451_ok,t144452_ok,t144453_ok,t144454_ok]
  decide +kernel
def t105139 : CertTree := (.branch false t144447 [(2,t144448),(5,t144449),(8,t144450)])
theorem t105139_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,9,6,0,4] [] [] t105139 = true := by
  dsimp only [t105139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144447_ok,t144448_ok,t144449_ok,t144450_ok]
  decide +kernel
def t105138 : CertTree := (.branch false t144443 [(2,t144444),(6,t144445),(8,t144446)])
theorem t105138_ok : checkTreeNode 11 72 10 [2,3,0,1,7,9,0,6,0,4] [] [] t105138 = true := by
  dsimp only [t105138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144443_ok,t144444_ok,t144445_ok,t144446_ok]
  decide +kernel
def t105137 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t105137_ok : checkTreeNode 11 72 10 [2,3,9,1,7,0,0,6,0,4] [] [] t105137 = true := by
  decide +kernel
def t105136 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t105136_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,0,6,0,4] [9] [] t105136 = true := by
  decide +kernel
def t66138 : CertTree := (.branch false t105196 [(2,t105197),(4,t105198),(5,t105199)])
theorem t66138_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,8,7,6,4] [] [] t66138 = true := by
  dsimp only [t66138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105196_ok,t105197_ok,t105198_ok,t105199_ok]
  decide +kernel
def t66137 : CertTree := (.branch false t105192 [(2,t105193),(4,t105194),(6,t105195)])
theorem t66137_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,0,7,6,4] [] [] t66137 = true := by
  dsimp only [t66137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105192_ok,t105193_ok,t105194_ok,t105195_ok]
  decide +kernel
def t66136 : CertTree := (.advance 3 5 t105191)
theorem t66136_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,0,7,6,4] [] [] t66136 = true := by
  dsimp only [t66136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105191_ok]
  decide +kernel
def t66135 : CertTree := (.conflictDup 0 3 7 9)
theorem t66135_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,0,7,6,4] [] [] t66135 = true := by
  decide +kernel
def t66134 : CertTree := (.dual 5 [(1,p 0x2279a294824418818c2),(2,p 0x79a294a)] [])
theorem t66134_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,0,7,6,4] [8] [] t66134 = true := by
  decide +kernel
def t66133 : CertTree := (.branch false t105187 [(2,t105188),(4,t105189),(5,t105190)])
theorem t66133_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,8,6,4] [] [] t66133 = true := by
  dsimp only [t66133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105187_ok,t105188_ok,t105189_ok,t105190_ok]
  decide +kernel
def t66132 : CertTree := (.branch false t105183 [(2,t105184),(4,t105185),(7,t105186)])
theorem t66132_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,7,0,6,4] [] [] t66132 = true := by
  dsimp only [t66132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105183_ok,t105184_ok,t105185_ok,t105186_ok]
  decide +kernel
def t66131 : CertTree := (.advance 3 5 t105182)
theorem t66131_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,7,0,6,4] [] [] t66131 = true := by
  dsimp only [t66131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105182_ok]
  decide +kernel
def t66130 : CertTree := (.dual 5 [(1,p 0x54841c79a2948),(1,p 0x21081a294a),(1,p 0x1a294a)] [])
theorem t66130_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,7,0,6,4] [] [] t66130 = true := by
  decide +kernel
def t66129 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t66129_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,0,6,4] [8] [] t66129 = true := by
  decide +kernel
def t66128 : CertTree := (.branch false t105178 [(2,t105179),(4,t105180),(6,t105181)])
theorem t66128_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,8,6,4] [] [] t66128 = true := by
  dsimp only [t66128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105178_ok,t105179_ok,t105180_ok,t105181_ok]
  decide +kernel
def t66127 : CertTree := (.branch false t105174 [(2,t105175),(4,t105176),(7,t105177)])
theorem t66127_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,8,0,6,4] [] [] t66127 = true := by
  dsimp only [t66127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105174_ok,t105175_ok,t105176_ok,t105177_ok]
  decide +kernel
def t66126 : CertTree := (.advance 3 5 t105173)
theorem t66126_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,0,0,6,4] [] [] t66126 = true := by
  dsimp only [t66126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105173_ok]
  decide +kernel
def t66125 : CertTree := (.dual 8 [(1,p 0x15447398314a),(2,p 0x113c7398314a),(1,p 0x44739c314a)] [])
theorem t66125_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,0,0,6,4] [] [] t66125 = true := by
  decide +kernel
def t66124 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t66124_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,0,6,4] [8] [] t66124 = true := by
  decide +kernel
def t66123 : CertTree := (.branch false t105168 [(2,t105169),(5,t105170),(6,t105171),(7,t105172)])
theorem t66123_ok : checkTreeNode 11 72 9 [2,3,0,1,7,0,0,0,6,4] [] [] t66123 = true := by
  dsimp only [t66123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105168_ok,t105169_ok,t105170_ok,t105171_ok,t105172_ok]
  decide +kernel
def t66122 : CertTree := (.branch false t105164 [(2,t105165),(4,t105166),(5,t105167)])
theorem t66122_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,8,6,7,4] [] [] t66122 = true := by
  dsimp only [t66122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105164_ok,t105165_ok,t105166_ok,t105167_ok]
  decide +kernel
def t66121 : CertTree := (.branch false t105160 [(2,t105161),(4,t105162),(6,t105163)])
theorem t66121_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,0,6,7,4] [] [] t66121 = true := by
  dsimp only [t66121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105160_ok,t105161_ok,t105162_ok,t105163_ok]
  decide +kernel
def t66120 : CertTree := (.advance 3 5 t105159)
theorem t66120_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,0,6,7,4] [] [] t66120 = true := by
  dsimp only [t66120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105159_ok]
  decide +kernel
def t66119 : CertTree := (.conflictDup 1 3 8 10)
theorem t66119_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,0,6,7,4] [] [] t66119 = true := by
  decide +kernel
def t66118 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66118_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,0,6,7,4] [8] [] t66118 = true := by
  decide +kernel
def t66117 : CertTree := (.branch false t105155 [(2,t105156),(4,t105157),(5,t105158)])
theorem t66117_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,6,8,4] [] [] t66117 = true := by
  dsimp only [t66117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105155_ok,t105156_ok,t105157_ok,t105158_ok]
  decide +kernel
def t66116 : CertTree := (.branch false t105151 [(2,t105152),(4,t105153),(8,t105154)])
theorem t66116_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,7,6,0,4] [] [] t66116 = true := by
  dsimp only [t66116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105151_ok,t105152_ok,t105153_ok,t105154_ok]
  decide +kernel
def t66115 : CertTree := (.advance 3 5 t105150)
theorem t66115_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,7,6,0,4] [] [] t66115 = true := by
  dsimp only [t66115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105150_ok]
  decide +kernel
def t66114 : CertTree := (.conflictDup 0 3 6 8)
theorem t66114_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,7,6,0,4] [] [] t66114 = true := by
  decide +kernel
def t66113 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66113_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,6,0,4] [8] [] t66113 = true := by
  decide +kernel
def t66112 : CertTree := (.branch false t105146 [(2,t105147),(4,t105148),(6,t105149)])
theorem t66112_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,6,8,4] [] [] t66112 = true := by
  dsimp only [t66112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105146_ok,t105147_ok,t105148_ok,t105149_ok]
  decide +kernel
def t66111 : CertTree := (.branch false t105142 [(2,t105143),(4,t105144),(8,t105145)])
theorem t66111_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,8,6,0,4] [] [] t66111 = true := by
  dsimp only [t66111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105142_ok,t105143_ok,t105144_ok,t105145_ok]
  decide +kernel
def t66110 : CertTree := (.advance 3 5 t105141)
theorem t66110_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,0,6,0,4] [] [] t66110 = true := by
  dsimp only [t66110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105141_ok]
  decide +kernel
def t66109 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66109_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,0,6,0,4] [] [] t66109 = true := by
  decide +kernel
def t66108 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66108_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,6,0,4] [8] [] t66108 = true := by
  decide +kernel
def t66107 : CertTree := (.branch false t105136 [(2,t105137),(5,t105138),(6,t105139),(8,t105140)])
theorem t66107_ok : checkTreeNode 11 72 9 [2,3,0,1,7,0,0,6,0,4] [] [] t66107 = true := by
  dsimp only [t66107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105136_ok,t105137_ok,t105138_ok,t105139_ok,t105140_ok]
  decide +kernel
def t34957 : CertTree := (.branch false t66134 [(2,t66135),(4,t66136),(5,t66137),(6,t66138)])
theorem t34957_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,7,6,4] [] [] t34957 = true := by
  dsimp only [t34957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66134_ok,t66135_ok,t66136_ok,t66137_ok,t66138_ok]
  decide +kernel
def t34956 : CertTree := (.branch false t66129 [(2,t66130),(4,t66131),(5,t66132),(7,t66133)])
theorem t34956_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,7,0,6,4] [] [] t34956 = true := by
  dsimp only [t34956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66129_ok,t66130_ok,t66131_ok,t66132_ok,t66133_ok]
  decide +kernel
def t34955 : CertTree := (.branch false t66124 [(2,t66125),(4,t66126),(6,t66127),(7,t66128)])
theorem t34955_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,0,0,6,4] [] [] t34955 = true := by
  dsimp only [t34955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66124_ok,t66125_ok,t66126_ok,t66127_ok,t66128_ok]
  decide +kernel
def t34954 : CertTree := (.advance 3 5 t66123)
theorem t34954_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,0,0,6,4] [] [] t34954 = true := by
  dsimp only [t34954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66123_ok]
  decide +kernel
def t34953 : CertTree := (.conflictDup 1 3 8 10)
theorem t34953_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,0,0,6,4] [] [] t34953 = true := by
  decide +kernel
def t34952 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t34952_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,0,6,4] [7] [] t34952 = true := by
  decide +kernel
def t34951 : CertTree := (.branch false t66118 [(2,t66119),(4,t66120),(5,t66121),(6,t66122)])
theorem t34951_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,6,7,4] [] [] t34951 = true := by
  dsimp only [t34951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66118_ok,t66119_ok,t66120_ok,t66121_ok,t66122_ok]
  decide +kernel
def t34950 : CertTree := (.branch false t66113 [(2,t66114),(4,t66115),(5,t66116),(8,t66117)])
theorem t34950_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,7,6,0,4] [] [] t34950 = true := by
  dsimp only [t34950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66113_ok,t66114_ok,t66115_ok,t66116_ok,t66117_ok]
  decide +kernel
def t34949 : CertTree := (.branch false t66108 [(2,t66109),(4,t66110),(6,t66111),(8,t66112)])
theorem t34949_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,0,6,0,4] [] [] t34949 = true := by
  dsimp only [t34949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66108_ok,t66109_ok,t66110_ok,t66111_ok,t66112_ok]
  decide +kernel
def t34948 : CertTree := (.advance 3 5 t66107)
theorem t34948_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,0,6,0,4] [] [] t34948 = true := by
  dsimp only [t34948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66107_ok]
  decide +kernel
def t34947 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t34947_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,0,6,0,4] [] [] t34947 = true := by
  decide +kernel
def t34946 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t34946_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,6,0,4] [7] [] t34946 = true := by
  decide +kernel
def t15845 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t15845_ok : checkTreeNode 11 72 7 [2,0,0,1,4,0,0,0,0,3] [6] [] t15845 = true := by
  decide +kernel
def t15561 : CertTree := (.branch false t34952 [(2,t34953),(4,t34954),(5,t34955),(6,t34956),(7,t34957)])
theorem t15561_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,0,6,4] [] [] t15561 = true := by
  dsimp only [t15561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34952_ok,t34953_ok,t34954_ok,t34955_ok,t34956_ok,t34957_ok]
  decide +kernel
def t15560 : CertTree := (.branch false t34946 [(2,t34947),(4,t34948),(5,t34949),(6,t34950),(8,t34951)])
theorem t15560_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,6,0,4] [] [] t15560 = true := by
  dsimp only [t15560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34946_ok,t34947_ok,t34948_ok,t34949_ok,t34950_ok,t34951_ok]
  decide +kernel
end Pure11L72
