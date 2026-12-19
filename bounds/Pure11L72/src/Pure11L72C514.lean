import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229271 : CertTree := (.conflictDup 2 5 7 10)
theorem t229271_ok : checkTreeNode 11 72 17 [1,5,8,4,15,7,3,16,9,2] [] [] t229271 = true := by
  decide +kernel
def t229270 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t229270_ok : checkTreeNode 11 72 17 [1,5,8,4,15,7,3,0,9,2] [16] [] t229270 = true := by
  decide +kernel
def t229269 : CertTree := (.conflictDup 3 5 7 9)
theorem t229269_ok : checkTreeNode 11 72 17 [1,8,4,15,6,11,3,16,5,2] [10] [] t229269 = true := by
  decide +kernel
def t229268 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229268_ok : checkTreeNode 11 72 17 [1,8,4,15,6,11,3,0,5,2] [16,10] [] t229268 = true := by
  decide +kernel
def t229267 : CertTree := (.conflictDup 3 5 7 9)
theorem t229267_ok : checkTreeNode 11 72 17 [1,8,4,6,15,11,3,16,5,2] [] [] t229267 = true := by
  decide +kernel
def t229266 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t229266_ok : checkTreeNode 11 72 17 [1,8,4,6,15,11,3,0,5,2] [16] [] t229266 = true := by
  decide +kernel
def t227239 : CertTree := (.conflictDup 0 4 6 8)
theorem t227239_ok : checkTreeNode 11 72 16 [1,5,8,4,0,7,3,15,9,2] [] [] t227239 = true := by
  decide +kernel
def t227238 : CertTree := (.branch false t229270 [(7,t229271)])
theorem t227238_ok : checkTreeNode 11 72 16 [1,5,8,4,15,7,3,0,9,2] [] [] t227238 = true := by
  dsimp only [t227238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229270_ok,t229271_ok]
  decide +kernel
def t227237 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t227237_ok : checkTreeNode 11 72 16 [1,5,8,4,0,7,3,0,9,2] [15] [] t227237 = true := by
  decide +kernel
def t227236 : CertTree := (.conflictDup 4 7 7 9)
theorem t227236_ok : checkTreeNode 11 72 16 [1,8,4,0,6,11,3,15,5,2] [10] [] t227236 = true := by
  decide +kernel
def t227235 : CertTree := (.branch false t229268 [(7,t229269)])
theorem t227235_ok : checkTreeNode 11 72 16 [1,8,4,15,6,11,3,0,5,2] [10] [] t227235 = true := by
  dsimp only [t227235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229268_ok,t229269_ok]
  decide +kernel
def t227234 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t227234_ok : checkTreeNode 11 72 16 [1,8,4,0,6,11,3,0,5,2] [15,10] [] t227234 = true := by
  decide +kernel
def t227233 : CertTree := (.conflictDup 1 4 6 8)
theorem t227233_ok : checkTreeNode 11 72 16 [1,8,4,6,0,11,3,15,5,2] [] [] t227233 = true := by
  decide +kernel
def t227232 : CertTree := (.branch false t229266 [(7,t229267)])
theorem t227232_ok : checkTreeNode 11 72 16 [1,8,4,6,15,11,3,0,5,2] [] [] t227232 = true := by
  dsimp only [t227232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229266_ok,t229267_ok]
  decide +kernel
def t227231 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c62902946)] [])
theorem t227231_ok : checkTreeNode 11 72 16 [1,8,4,6,0,11,3,0,5,2] [15] [] t227231 = true := by
  decide +kernel
def t223397 : CertTree := (.conflictDup 0 3 6 10)
theorem t223397_ok : checkTreeNode 11 72 15 [1,5,14,4,12,10,3,8,7,2] [] [] t223397 = true := by
  decide +kernel
def t223396 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t223396_ok : checkTreeNode 11 72 15 [1,5,0,4,12,10,3,8,7,2] [14] [] t223396 = true := by
  decide +kernel
def t223395 : CertTree := (.branch false t227237 [(4,t227238),(7,t227239)])
theorem t223395_ok : checkTreeNode 11 72 15 [1,5,8,4,0,7,3,0,9,2] [] [] t223395 = true := by
  dsimp only [t223395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227237_ok,t227238_ok,t227239_ok]
  decide +kernel
def t223394 : CertTree := (.branch false t227234 [(3,t227235),(7,t227236)])
theorem t223394_ok : checkTreeNode 11 72 15 [1,8,4,0,6,11,3,0,5,2] [10] [] t223394 = true := by
  dsimp only [t223394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227234_ok,t227235_ok,t227236_ok]
  decide +kernel
def t223393 : CertTree := (.branch false t227231 [(4,t227232),(7,t227233)])
theorem t223393_ok : checkTreeNode 11 72 15 [1,8,4,6,0,11,3,0,5,2] [] [] t223393 = true := by
  dsimp only [t223393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227231_ok,t227232_ok,t227233_ok]
  decide +kernel
def t223392 : CertTree := (.conflictDup 2 5 7 10)
theorem t223392_ok : checkTreeNode 11 72 15 [1,8,4,6,11,0,3,14,5,2] [] [] t223392 = true := by
  decide +kernel
def t223391 : CertTree := (.conflictDup 3 5 5 7)
theorem t223391_ok : checkTreeNode 11 72 15 [1,8,4,6,11,14,3,0,5,2] [] [] t223391 = true := by
  decide +kernel
def t223390 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t223390_ok : checkTreeNode 11 72 15 [1,8,4,6,11,0,3,0,5,2] [14] [] t223390 = true := by
  decide +kernel
def t214360 : CertTree := (.conflictDup 0 4 7 10)
theorem t214360_ok : checkTreeNode 11 72 14 [1,11,5,4,0,7,3,13,6,2] [] [] t214360 = true := by
  decide +kernel
def t214359 : CertTree := (.conflictDup 1 4 4 6)
theorem t214359_ok : checkTreeNode 11 72 14 [1,11,5,4,13,7,3,0,6,2] [] [] t214359 = true := by
  decide +kernel
def t214358 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t214358_ok : checkTreeNode 11 72 14 [1,11,5,4,0,7,3,0,6,2] [13] [] t214358 = true := by
  decide +kernel
def t214357 : CertTree := (.branch false t223396 [(2,t223397)])
theorem t214357_ok : checkTreeNode 11 72 14 [1,5,0,4,12,10,3,8,7,2] [] [] t214357 = true := by
  dsimp only [t214357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223396_ok,t223397_ok]
  decide +kernel
def t214356 : CertTree := (.conflictDup 5 7 7 9)
theorem t214356_ok : checkTreeNode 11 72 14 [1,5,0,4,8,13,3,7,9,2] [] [] t214356 = true := by
  decide +kernel
def t214355 : CertTree := (.conflictDup 1 3 7 10)
theorem t214355_ok : checkTreeNode 11 72 14 [1,5,13,4,8,0,3,7,9,2] [] [] t214355 = true := by
  decide +kernel
def t214354 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t214354_ok : checkTreeNode 11 72 14 [1,5,0,4,8,0,3,7,9,2] [13] [] t214354 = true := by
  decide +kernel
def t214353 : CertTree := (.conflictDup 3 7 7 9)
theorem t214353_ok : checkTreeNode 11 72 14 [1,5,0,4,8,7,3,13,9,2] [] [] t214353 = true := by
  decide +kernel
def t214352 : CertTree := (.conflictDup 1 3 4 7)
theorem t214352_ok : checkTreeNode 11 72 14 [1,5,13,4,8,7,3,0,9,2] [] [] t214352 = true := by
  decide +kernel
def t214351 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t214351_ok : checkTreeNode 11 72 14 [1,5,0,4,8,7,3,0,9,2] [13] [] t214351 = true := by
  decide +kernel
def t214350 : CertTree := (.advance 0 3 t223395)
theorem t214350_ok : checkTreeNode 11 72 14 [1,5,8,4,0,7,3,0,9,2] [] [] t214350 = true := by
  dsimp only [t214350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223395_ok]
  decide +kernel
def t214349 : CertTree := (.conflictDup 4 6 6 9)
theorem t214349_ok : checkTreeNode 11 72 14 [1,5,0,4,7,13,3,9,8,2] [] [] t214349 = true := by
  decide +kernel
def t214348 : CertTree := (.conflictDup 0 3 7 10)
theorem t214348_ok : checkTreeNode 11 72 14 [1,5,13,4,7,0,3,9,8,2] [] [] t214348 = true := by
  decide +kernel
def t214347 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t214347_ok : checkTreeNode 11 72 14 [1,5,0,4,7,0,3,9,8,2] [13] [] t214347 = true := by
  decide +kernel
def t214346 : CertTree := (.conflictDup 3 7 7 10)
theorem t214346_ok : checkTreeNode 11 72 14 [1,5,0,4,7,9,3,13,8,2] [] [] t214346 = true := by
  decide +kernel
def t214345 : CertTree := (.conflictDup 0 3 4 7)
theorem t214345_ok : checkTreeNode 11 72 14 [1,5,13,4,7,9,3,0,8,2] [] [] t214345 = true := by
  decide +kernel
def t214344 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t214344_ok : checkTreeNode 11 72 14 [1,5,0,4,7,9,3,0,8,2] [13] [] t214344 = true := by
  decide +kernel
def t214343 : CertTree := (.conflictDup 0 4 6 10)
theorem t214343_ok : checkTreeNode 11 72 14 [1,10,4,8,0,6,3,13,5,2] [] [] t214343 = true := by
  decide +kernel
def t214342 : CertTree := (.conflictDup 1 4 4 7)
theorem t214342_ok : checkTreeNode 11 72 14 [1,10,4,8,13,6,3,0,5,2] [] [] t214342 = true := by
  decide +kernel
def t214341 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t214341_ok : checkTreeNode 11 72 14 [1,10,4,8,0,6,3,0,5,2] [13] [] t214341 = true := by
  decide +kernel
def t214340 : CertTree := (.advance 5 7 t223394)
theorem t214340_ok : checkTreeNode 11 72 14 [1,8,4,0,6,11,3,0,5,2] [10] [] t214340 = true := by
  dsimp only [t214340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223394_ok]
  decide +kernel
def t214339 : CertTree := (.advance 5 7 t223393)
theorem t214339_ok : checkTreeNode 11 72 14 [1,8,4,6,0,11,3,0,5,2] [] [] t214339 = true := by
  dsimp only [t214339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223393_ok]
  decide +kernel
def t214338 : CertTree := (.branch false t223390 [(5,t223391),(7,t223392)])
theorem t214338_ok : checkTreeNode 11 72 14 [1,8,4,6,11,0,3,0,5,2] [] [] t214338 = true := by
  dsimp only [t214338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223390_ok,t223391_ok,t223392_ok]
  decide +kernel
def t196039 : CertTree := (.conflictDup 4 6 7 10)
theorem t196039_ok : checkTreeNode 11 72 13 [1,0,5,4,12,7,3,11,6,2] [] [] t196039 = true := by
  decide +kernel
def t196038 : CertTree := (.conflictDup 1 3 7 9)
theorem t196038_ok : checkTreeNode 11 72 13 [1,12,5,4,0,7,3,11,6,2] [] [] t196038 = true := by
  decide +kernel
def t196037 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196037_ok : checkTreeNode 11 72 13 [1,0,5,4,0,7,3,11,6,2] [12] [] t196037 = true := by
  decide +kernel
def t196036 : CertTree := (.conflictDup 2 5 7 10)
theorem t196036_ok : checkTreeNode 11 72 13 [1,0,5,4,11,7,3,12,6,2] [] [] t196036 = true := by
  decide +kernel
def t196035 : CertTree := (.conflictDup 1 4 4 7)
theorem t196035_ok : checkTreeNode 11 72 13 [1,12,5,4,11,7,3,0,6,2] [] [] t196035 = true := by
  decide +kernel
def t196034 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t196034_ok : checkTreeNode 11 72 13 [1,0,5,4,11,7,3,0,6,2] [12] [] t196034 = true := by
  decide +kernel
def t196033 : CertTree := (.branch false t214358 [(4,t214359),(7,t214360)])
theorem t196033_ok : checkTreeNode 11 72 13 [1,11,5,4,0,7,3,0,6,2] [] [] t196033 = true := by
  dsimp only [t196033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214358_ok,t214359_ok,t214360_ok]
  decide +kernel
def t196032 : CertTree := (.advance 5 7 t214357)
theorem t196032_ok : checkTreeNode 11 72 13 [1,5,0,4,12,10,3,8,7,2] [] [] t196032 = true := by
  dsimp only [t196032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214357_ok]
  decide +kernel
def t196031 : CertTree := (.conflictDup 1 3 7 10)
theorem t196031_ok : checkTreeNode 11 72 13 [1,5,12,4,0,10,3,8,7,2] [] [] t196031 = true := by
  decide +kernel
def t196030 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196030_ok : checkTreeNode 11 72 13 [1,5,0,4,0,10,3,8,7,2] [12] [] t196030 = true := by
  decide +kernel
def t196029 : CertTree := (.conflictDup 5 7 7 9)
theorem t196029_ok : checkTreeNode 11 72 13 [1,5,0,4,10,12,3,8,7,2] [] [] t196029 = true := by
  decide +kernel
def t196028 : CertTree := (.conflictDup 1 3 7 10)
theorem t196028_ok : checkTreeNode 11 72 13 [1,5,12,4,10,0,3,8,7,2] [] [] t196028 = true := by
  decide +kernel
def t196027 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t196027_ok : checkTreeNode 11 72 13 [1,5,0,4,10,0,3,8,7,2] [12] [] t196027 = true := by
  decide +kernel
def t196026 : CertTree := (.conflictDup 4 6 6 9)
theorem t196026_ok : checkTreeNode 11 72 13 [1,5,0,4,12,8,3,10,7,2] [] [] t196026 = true := by
  decide +kernel
def t196025 : CertTree := (.conflictDup 1 3 7 9)
theorem t196025_ok : checkTreeNode 11 72 13 [1,5,12,4,0,8,3,10,7,2] [] [] t196025 = true := by
  decide +kernel
def t196024 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t196024_ok : checkTreeNode 11 72 13 [1,5,0,4,0,8,3,10,7,2] [12] [] t196024 = true := by
  decide +kernel
def t196023 : CertTree := (.conflictDup 4 7 7 10)
theorem t196023_ok : checkTreeNode 11 72 13 [1,5,0,4,10,8,3,12,7,2] [] [] t196023 = true := by
  decide +kernel
def t196022 : CertTree := (.conflictDup 1 4 4 7)
theorem t196022_ok : checkTreeNode 11 72 13 [1,5,12,4,10,8,3,0,7,2] [] [] t196022 = true := by
  decide +kernel
def t196021 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t196021_ok : checkTreeNode 11 72 13 [1,5,0,4,10,8,3,0,7,2] [12] [] t196021 = true := by
  decide +kernel
def t196020 : CertTree := (.conflictDup 1 4 7 9)
theorem t196020_ok : checkTreeNode 11 72 13 [1,5,10,4,0,8,3,12,7,2] [] [] t196020 = true := by
  decide +kernel
def t196019 : CertTree := (.conflictDup 0 4 4 6)
theorem t196019_ok : checkTreeNode 11 72 13 [1,5,10,4,12,8,3,0,7,2] [] [] t196019 = true := by
  decide +kernel
def t196018 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c72902946)] [])
theorem t196018_ok : checkTreeNode 11 72 13 [1,5,10,4,0,8,3,0,7,2] [12] [] t196018 = true := by
  decide +kernel
def t196017 : CertTree := (.conflictDup 3 6 7 10)
theorem t196017_ok : checkTreeNode 11 72 13 [1,5,0,4,9,8,3,7,12,2] [] [] t196017 = true := by
  decide +kernel
def t196016 : CertTree := (.conflictDup 0 3 5 8)
theorem t196016_ok : checkTreeNode 11 72 13 [1,5,12,4,9,8,3,7,0,2] [] [] t196016 = true := by
  decide +kernel
def t196015 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196015_ok : checkTreeNode 11 72 13 [1,5,0,4,9,8,3,7,0,2] [12] [] t196015 = true := by
  decide +kernel
def t196014 : CertTree := (.branch false t214354 [(2,t214355),(5,t214356)])
theorem t196014_ok : checkTreeNode 11 72 13 [1,5,0,4,8,0,3,7,9,2] [] [] t196014 = true := by
  dsimp only [t196014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214354_ok,t214355_ok,t214356_ok]
  decide +kernel
def t196013 : CertTree := (.conflictDup 3 6 7 9)
theorem t196013_ok : checkTreeNode 11 72 13 [1,5,0,4,9,7,3,8,12,2] [] [] t196013 = true := by
  decide +kernel
def t196012 : CertTree := (.conflictDup 0 3 5 8)
theorem t196012_ok : checkTreeNode 11 72 13 [1,5,12,4,9,7,3,8,0,2] [] [] t196012 = true := by
  decide +kernel
def t196011 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196011_ok : checkTreeNode 11 72 13 [1,5,0,4,9,7,3,8,0,2] [12] [] t196011 = true := by
  decide +kernel
def t196010 : CertTree := (.branch false t214351 [(2,t214352),(7,t214353)])
theorem t196010_ok : checkTreeNode 11 72 13 [1,5,0,4,8,7,3,0,9,2] [] [] t196010 = true := by
  dsimp only [t196010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214351_ok,t214352_ok,t214353_ok]
  decide +kernel
def t196009 : CertTree := (.advance 1 3 t214350)
theorem t196009_ok : checkTreeNode 11 72 13 [1,5,8,4,0,7,3,0,9,2] [] [] t196009 = true := by
  dsimp only [t196009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214350_ok]
  decide +kernel
def t196008 : CertTree := (.branch false t214347 [(2,t214348),(5,t214349)])
theorem t196008_ok : checkTreeNode 11 72 13 [1,5,0,4,7,0,3,9,8,2] [] [] t196008 = true := by
  dsimp only [t196008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214347_ok,t214348_ok,t214349_ok]
  decide +kernel
def t196007 : CertTree := (.branch false t214344 [(2,t214345),(7,t214346)])
theorem t196007_ok : checkTreeNode 11 72 13 [1,5,0,4,7,9,3,0,8,2] [] [] t196007 = true := by
  dsimp only [t196007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214344_ok,t214345_ok,t214346_ok]
  decide +kernel
def t196006 : CertTree := (.conflictDup 2 5 7 9)
theorem t196006_ok : checkTreeNode 11 72 13 [1,5,9,4,7,0,3,12,8,2] [] [] t196006 = true := by
  decide +kernel
def t196005 : CertTree := (.conflictDup 0 3 5 7)
theorem t196005_ok : checkTreeNode 11 72 13 [1,5,9,4,7,12,3,0,8,2] [] [] t196005 = true := by
  decide +kernel
def t196004 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196004_ok : checkTreeNode 11 72 13 [1,5,9,4,7,0,3,0,8,2] [12] [] t196004 = true := by
  decide +kernel
def t196003 : CertTree := (.branch false t214341 [(4,t214342),(7,t214343)])
theorem t196003_ok : checkTreeNode 11 72 13 [1,10,4,8,0,6,3,0,5,2] [] [] t196003 = true := by
  dsimp only [t196003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214341_ok,t214342_ok,t214343_ok]
  decide +kernel
def t196002 : CertTree := (.advance 0 3 t214340)
theorem t196002_ok : checkTreeNode 11 72 13 [1,8,4,0,6,11,3,0,5,2] [10] [] t196002 = true := by
  dsimp only [t196002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214340_ok]
  decide +kernel
def t196001 : CertTree := (.conflictDup 2 5 7 10)
theorem t196001_ok : checkTreeNode 11 72 13 [1,0,4,6,9,8,3,12,5,2] [] [] t196001 = true := by
  decide +kernel
def t196000 : CertTree := (.conflictDup 0 3 4 6)
theorem t196000_ok : checkTreeNode 11 72 13 [1,12,4,6,9,8,3,0,5,2] [] [] t196000 = true := by
  decide +kernel
def t195999 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195999_ok : checkTreeNode 11 72 13 [1,0,4,6,9,8,3,0,5,2] [12] [] t195999 = true := by
  decide +kernel
def t195998 : CertTree := (.advance 0 3 t214339)
theorem t195998_ok : checkTreeNode 11 72 13 [1,8,4,6,0,11,3,0,5,2] [] [] t195998 = true := by
  dsimp only [t195998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214339_ok]
  decide +kernel
def t195997 : CertTree := (.advance 0 3 t214338)
theorem t195997_ok : checkTreeNode 11 72 13 [1,8,4,6,11,0,3,0,5,2] [] [] t195997 = true := by
  dsimp only [t195997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214338_ok]
  decide +kernel
def t167357 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t167357_ok : checkTreeNode 11 72 12 [1,0,5,4,0,11,3,7,6,2] [] [] t167357 = true := by
  decide +kernel
def t167356 : CertTree := (.conflictDup 3 5 7 10)
theorem t167356_ok : checkTreeNode 11 72 12 [1,0,5,4,11,0,3,7,6,2] [] [] t167356 = true := by
  decide +kernel
def t167355 : CertTree := (.conflictDup 1 3 6 9)
theorem t167355_ok : checkTreeNode 11 72 12 [1,11,5,4,0,0,3,7,6,2] [] [] t167355 = true := by
  decide +kernel
def t167354 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t167354_ok : checkTreeNode 11 72 12 [1,0,5,4,0,0,3,7,6,2] [11] [] t167354 = true := by
  decide +kernel
def t167353 : CertTree := (.branch false t196037 [(1,t196038),(4,t196039)])
theorem t167353_ok : checkTreeNode 11 72 12 [1,0,5,4,0,7,3,11,6,2] [] [] t167353 = true := by
  dsimp only [t167353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196037_ok,t196038_ok,t196039_ok]
  decide +kernel
def t167352 : CertTree := (.branch false t196034 [(1,t196035),(7,t196036)])
theorem t167352_ok : checkTreeNode 11 72 12 [1,0,5,4,11,7,3,0,6,2] [] [] t167352 = true := by
  dsimp only [t167352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196034_ok,t196035_ok,t196036_ok]
  decide +kernel
def t167351 : CertTree := (.advance 0 2 t196033)
theorem t167351_ok : checkTreeNode 11 72 12 [1,11,5,4,0,7,3,0,6,2] [] [] t167351 = true := by
  dsimp only [t167351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196033_ok]
  decide +kernel
def t167350 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t167350_ok : checkTreeNode 11 72 12 [1,0,5,4,0,7,3,0,6,2] [11] [] t167350 = true := by
  decide +kernel
def t167349 : CertTree := (.branch false t196030 [(2,t196031),(4,t196032)])
theorem t167349_ok : checkTreeNode 11 72 12 [1,5,0,4,0,10,3,8,7,2] [] [] t167349 = true := by
  dsimp only [t167349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196030_ok,t196031_ok,t196032_ok]
  decide +kernel
def t167348 : CertTree := (.branch false t196027 [(2,t196028),(5,t196029)])
theorem t167348_ok : checkTreeNode 11 72 12 [1,5,0,4,10,0,3,8,7,2] [] [] t167348 = true := by
  dsimp only [t167348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196027_ok,t196028_ok,t196029_ok]
  decide +kernel
def t167347 : CertTree := (.branch false t196024 [(2,t196025),(4,t196026)])
theorem t167347_ok : checkTreeNode 11 72 12 [1,5,0,4,0,8,3,10,7,2] [] [] t167347 = true := by
  dsimp only [t167347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196024_ok,t196025_ok,t196026_ok]
  decide +kernel
def t167346 : CertTree := (.branch false t196021 [(2,t196022),(7,t196023)])
theorem t167346_ok : checkTreeNode 11 72 12 [1,5,0,4,10,8,3,0,7,2] [] [] t167346 = true := by
  dsimp only [t167346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196021_ok,t196022_ok,t196023_ok]
  decide +kernel
def t167345 : CertTree := (.branch false t196018 [(4,t196019),(7,t196020)])
theorem t167345_ok : checkTreeNode 11 72 12 [1,5,10,4,0,8,3,0,7,2] [] [] t167345 = true := by
  dsimp only [t167345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196018_ok,t196019_ok,t196020_ok]
  decide +kernel
def t167344 : CertTree := (.conflictDup 4 6 7 10)
theorem t167344_ok : checkTreeNode 11 72 12 [1,5,0,4,8,11,3,10,7,2] [] [] t167344 = true := by
  decide +kernel
def t167343 : CertTree := (.conflictDup 0 3 7 9)
theorem t167343_ok : checkTreeNode 11 72 12 [1,5,11,4,8,0,3,10,7,2] [] [] t167343 = true := by
  decide +kernel
def t167342 : CertTree := (.dual 9998 [(667,p 0x4c731439882c518820c2),(666,p 0x44731439882c418820c2)] [])
theorem t167342_ok : checkTreeNode 11 72 12 [1,5,0,4,8,0,3,10,7,2] [11] [] t167342 = true := by
  decide +kernel
def t167341 : CertTree := (.conflictDup 4 6 7 9)
theorem t167341_ok : checkTreeNode 11 72 12 [1,5,0,4,8,10,3,11,7,2] [] [] t167341 = true := by
  decide +kernel
def t167340 : CertTree := (.conflictDup 0 4 4 7)
theorem t167340_ok : checkTreeNode 11 72 12 [1,5,11,4,8,10,3,0,7,2] [] [] t167340 = true := by
  decide +kernel
def t167339 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t167339_ok : checkTreeNode 11 72 12 [1,5,0,4,8,10,3,0,7,2] [11] [] t167339 = true := by
  decide +kernel
def t167338 : CertTree := (.conflictDup 0 4 7 10)
theorem t167338_ok : checkTreeNode 11 72 12 [1,5,10,4,8,0,3,11,7,2] [] [] t167338 = true := by
  decide +kernel
def t167337 : CertTree := (.conflictDup 2 4 5 7)
theorem t167337_ok : checkTreeNode 11 72 12 [1,5,10,4,8,11,3,0,7,2] [] [] t167337 = true := by
  decide +kernel
def t167336 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167336_ok : checkTreeNode 11 72 12 [1,5,10,4,8,0,3,0,7,2] [11] [] t167336 = true := by
  decide +kernel
def t167335 : CertTree := (.branch false t196015 [(2,t196016),(8,t196017)])
theorem t167335_ok : checkTreeNode 11 72 12 [1,5,0,4,9,8,3,7,0,2] [] [] t167335 = true := by
  dsimp only [t167335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196015_ok,t196016_ok,t196017_ok]
  decide +kernel
def t167334 : CertTree := (.advance 3 5 t196014)
theorem t167334_ok : checkTreeNode 11 72 12 [1,5,0,4,8,0,3,7,9,2] [] [] t167334 = true := by
  dsimp only [t167334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196014_ok]
  decide +kernel
def t167333 : CertTree := (.conflictDup 2 4 8 10)
theorem t167333_ok : checkTreeNode 11 72 12 [1,5,9,4,8,0,3,7,11,2] [] [] t167333 = true := by
  decide +kernel
def t167332 : CertTree := (.conflictDup 2 5 5 8)
theorem t167332_ok : checkTreeNode 11 72 12 [1,5,9,4,8,11,3,7,0,2] [] [] t167332 = true := by
  decide +kernel
def t167331 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167331_ok : checkTreeNode 11 72 12 [1,5,9,4,8,0,3,7,0,2] [11] [] t167331 = true := by
  decide +kernel
def t167330 : CertTree := (.branch false t196011 [(2,t196012),(8,t196013)])
theorem t167330_ok : checkTreeNode 11 72 12 [1,5,0,4,9,7,3,8,0,2] [] [] t167330 = true := by
  dsimp only [t167330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196011_ok,t196012_ok,t196013_ok]
  decide +kernel
def t167329 : CertTree := (.advance 3 5 t196010)
theorem t167329_ok : checkTreeNode 11 72 12 [1,5,0,4,8,7,3,0,9,2] [] [] t167329 = true := by
  dsimp only [t167329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196010_ok]
  decide +kernel
def t167328 : CertTree := (.advance 2 4 t196009)
theorem t167328_ok : checkTreeNode 11 72 12 [1,5,8,4,0,7,3,0,9,2] [] [] t167328 = true := by
  dsimp only [t167328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196009_ok]
  decide +kernel
def t167327 : CertTree := (.advance 6 8 t196008)
theorem t167327_ok : checkTreeNode 11 72 12 [1,5,0,4,7,0,3,9,8,2] [] [] t167327 = true := by
  dsimp only [t167327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196008_ok]
  decide +kernel
def t167326 : CertTree := (.advance 5 7 t196007)
theorem t167326_ok : checkTreeNode 11 72 12 [1,5,0,4,7,9,3,0,8,2] [] [] t167326 = true := by
  dsimp only [t167326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196007_ok]
  decide +kernel
def t167325 : CertTree := (.branch false t196004 [(5,t196005),(7,t196006)])
theorem t167325_ok : checkTreeNode 11 72 12 [1,5,9,4,7,0,3,0,8,2] [] [] t167325 = true := by
  dsimp only [t167325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196004_ok,t196005_ok,t196006_ok]
  decide +kernel
def t167324 : CertTree := (.conflictDup 3 5 7 10)
theorem t167324_ok : checkTreeNode 11 72 12 [1,0,4,8,10,6,3,11,5,2] [] [] t167324 = true := by
  decide +kernel
def t167323 : CertTree := (.conflictDup 0 3 4 6)
theorem t167323_ok : checkTreeNode 11 72 12 [1,11,4,8,10,6,3,0,5,2] [] [] t167323 = true := by
  decide +kernel
def t167322 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167322_ok : checkTreeNode 11 72 12 [1,0,4,8,10,6,3,0,5,2] [11] [] t167322 = true := by
  decide +kernel
def t167321 : CertTree := (.advance 2 4 t196003)
theorem t167321_ok : checkTreeNode 11 72 12 [1,10,4,8,0,6,3,0,5,2] [] [] t167321 = true := by
  dsimp only [t167321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196003_ok]
  decide +kernel
def t167320 : CertTree := (.conflictDup 3 5 7 9)
theorem t167320_ok : checkTreeNode 11 72 12 [1,8,4,10,6,0,3,11,5,2] [] [] t167320 = true := by
  decide +kernel
def t167319 : CertTree := (.conflictDup 2 4 5 7)
theorem t167319_ok : checkTreeNode 11 72 12 [1,8,4,10,6,11,3,0,5,2] [] [] t167319 = true := by
  decide +kernel
def t167318 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167318_ok : checkTreeNode 11 72 12 [1,8,4,10,6,0,3,0,5,2] [11] [] t167318 = true := by
  decide +kernel
def t167317 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t167317_ok : checkTreeNode 11 72 12 [1,8,4,0,6,0,3,11,5,2] [10] [] t167317 = true := by
  decide +kernel
def t167316 : CertTree := (.advance 1 3 t196002)
theorem t167316_ok : checkTreeNode 11 72 12 [1,8,4,0,6,11,3,0,5,2] [10] [] t167316 = true := by
  dsimp only [t167316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196002_ok]
  decide +kernel
def t167315 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167315_ok : checkTreeNode 11 72 12 [1,8,4,11,6,0,3,0,5,2] [10] [] t167315 = true := by
  decide +kernel
def t167314 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167314_ok : checkTreeNode 11 72 12 [1,8,4,0,6,0,3,0,5,2] [11,10] [] t167314 = true := by
  decide +kernel
def t167313 : CertTree := (.branch false t195999 [(1,t196000),(7,t196001)])
theorem t167313_ok : checkTreeNode 11 72 12 [1,0,4,6,9,8,3,0,5,2] [] [] t167313 = true := by
  dsimp only [t167313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195999_ok,t196000_ok,t196001_ok]
  decide +kernel
def t167312 : CertTree := (.conflictDup 2 5 7 10)
theorem t167312_ok : checkTreeNode 11 72 12 [1,0,4,6,8,9,3,11,5,2] [] [] t167312 = true := by
  decide +kernel
def t167311 : CertTree := (.conflictDup 0 2 5 7)
theorem t167311_ok : checkTreeNode 11 72 12 [1,11,4,6,8,9,3,0,5,2] [] [] t167311 = true := by
  decide +kernel
def t167310 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167310_ok : checkTreeNode 11 72 12 [1,0,4,6,8,9,3,0,5,2] [11] [] t167310 = true := by
  decide +kernel
def t167309 : CertTree := (.conflictDup 1 4 7 10)
theorem t167309_ok : checkTreeNode 11 72 12 [1,8,4,6,0,0,3,11,5,2] [] [] t167309 = true := by
  decide +kernel
def t167308 : CertTree := (.advance 1 3 t195998)
theorem t167308_ok : checkTreeNode 11 72 12 [1,8,4,6,0,11,3,0,5,2] [] [] t167308 = true := by
  dsimp only [t167308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195998_ok]
  decide +kernel
def t167307 : CertTree := (.advance 1 3 t195997)
theorem t167307_ok : checkTreeNode 11 72 12 [1,8,4,6,11,0,3,0,5,2] [] [] t167307 = true := by
  dsimp only [t167307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195997_ok]
  decide +kernel
def t167306 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t167306_ok : checkTreeNode 11 72 12 [1,8,4,6,0,0,3,0,5,2] [11] [] t167306 = true := by
  decide +kernel
def t130761 : CertTree := (.branch false t167354 [(1,t167355),(4,t167356),(5,t167357)])
theorem t130761_ok : checkTreeNode 11 72 11 [1,0,5,4,0,0,3,7,6,2] [] [] t130761 = true := by
  dsimp only [t130761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167354_ok,t167355_ok,t167356_ok,t167357_ok]
  decide +kernel
def t130760 : CertTree := (.branch false t167350 [(1,t167351),(4,t167352),(7,t167353)])
theorem t130760_ok : checkTreeNode 11 72 11 [1,0,5,4,0,7,3,0,6,2] [] [] t130760 = true := by
  dsimp only [t130760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167350_ok,t167351_ok,t167352_ok,t167353_ok]
  decide +kernel
def t130759 : CertTree := (.conflictDup 2 5 7 9)
theorem t130759_ok : checkTreeNode 11 72 11 [1,0,5,4,7,0,3,10,6,2] [] [] t130759 = true := by
  decide +kernel
def t130758 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t130758_ok : checkTreeNode 11 72 11 [1,0,5,4,7,10,3,0,6,2] [] [] t130758 = true := by
  decide +kernel
def t130757 : CertTree := (.conflictDup 0 2 3 5)
theorem t130757_ok : checkTreeNode 11 72 11 [1,10,5,4,7,0,3,0,6,2] [] [] t130757 = true := by
  decide +kernel
def t130756 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t130756_ok : checkTreeNode 11 72 11 [1,0,5,4,7,0,3,0,6,2] [10] [] t130756 = true := by
  decide +kernel
def t130755 : CertTree := (.advance 6 8 t167349)
theorem t130755_ok : checkTreeNode 11 72 11 [1,5,0,4,0,10,3,8,7,2] [] [] t130755 = true := by
  dsimp only [t130755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167349_ok]
  decide +kernel
def t130754 : CertTree := (.advance 6 8 t167348)
theorem t130754_ok : checkTreeNode 11 72 11 [1,5,0,4,10,0,3,8,7,2] [] [] t130754 = true := by
  dsimp only [t130754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167348_ok]
  decide +kernel
def t130753 : CertTree := (.conflictDup 1 3 7 9)
theorem t130753_ok : checkTreeNode 11 72 11 [1,5,10,4,0,0,3,8,7,2] [] [] t130753 = true := by
  decide +kernel
def t130752 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t130752_ok : checkTreeNode 11 72 11 [1,5,0,4,0,0,3,8,7,2] [10] [] t130752 = true := by
  decide +kernel
def t130751 : CertTree := (.advance 5 7 t167347)
theorem t130751_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,3,10,7,2] [] [] t130751 = true := by
  dsimp only [t130751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167347_ok]
  decide +kernel
def t130750 : CertTree := (.advance 5 7 t167346)
theorem t130750_ok : checkTreeNode 11 72 11 [1,5,0,4,10,8,3,0,7,2] [] [] t130750 = true := by
  dsimp only [t130750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167346_ok]
  decide +kernel
def t130749 : CertTree := (.advance 5 7 t167345)
theorem t130749_ok : checkTreeNode 11 72 11 [1,5,10,4,0,8,3,0,7,2] [] [] t130749 = true := by
  dsimp only [t130749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167345_ok]
  decide +kernel
def t130748 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t130748_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,3,0,7,2] [10] [] t130748 = true := by
  decide +kernel
def t130747 : CertTree := (.branch false t167342 [(2,t167343),(5,t167344)])
theorem t130747_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,3,10,7,2] [] [] t130747 = true := by
  dsimp only [t130747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167342_ok,t167343_ok,t167344_ok]
  decide +kernel
def t130746 : CertTree := (.branch false t167339 [(2,t167340),(7,t167341)])
theorem t130746_ok : checkTreeNode 11 72 11 [1,5,0,4,8,10,3,0,7,2] [] [] t130746 = true := by
  dsimp only [t130746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167339_ok,t167340_ok,t167341_ok]
  decide +kernel
def t130745 : CertTree := (.branch false t167336 [(5,t167337),(7,t167338)])
theorem t130745_ok : checkTreeNode 11 72 11 [1,5,10,4,8,0,3,0,7,2] [] [] t130745 = true := by
  dsimp only [t130745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167336_ok,t167337_ok,t167338_ok]
  decide +kernel
def t130744 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t130744_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,3,0,7,2] [10] [] t130744 = true := by
  decide +kernel
def t130743 : CertTree := (.conflictDup 1 4 7 9)
theorem t130743_ok : checkTreeNode 11 72 11 [1,5,8,4,0,0,3,10,7,2] [] [] t130743 = true := by
  decide +kernel
def t130742 : CertTree := (.conflictDup 1 3 5 7)
theorem t130742_ok : checkTreeNode 11 72 11 [1,5,8,4,0,10,3,0,7,2] [] [] t130742 = true := by
  decide +kernel
def t130741 : CertTree := (.conflictDup 0 3 3 5)
theorem t130741_ok : checkTreeNode 11 72 11 [1,5,8,4,10,0,3,0,7,2] [] [] t130741 = true := by
  decide +kernel
def t130740 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t130740_ok : checkTreeNode 11 72 11 [1,5,8,4,0,0,3,0,7,2] [10] [] t130740 = true := by
  decide +kernel
def t130739 : CertTree := (.advance 5 7 t167335)
theorem t130739_ok : checkTreeNode 11 72 11 [1,5,0,4,9,8,3,7,0,2] [] [] t130739 = true := by
  dsimp only [t130739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167335_ok]
  decide +kernel
def t130738 : CertTree := (.advance 8 10 t167334)
theorem t130738_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,3,7,9,2] [] [] t130738 = true := by
  dsimp only [t130738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167334_ok]
  decide +kernel
def t130737 : CertTree := (.branch false t167331 [(5,t167332),(8,t167333)])
theorem t130737_ok : checkTreeNode 11 72 11 [1,5,9,4,8,0,3,7,0,2] [] [] t130737 = true := by
  dsimp only [t130737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167331_ok,t167332_ok,t167333_ok]
  decide +kernel
def t130736 : CertTree := (.advance 6 8 t167330)
theorem t130736_ok : checkTreeNode 11 72 11 [1,5,0,4,9,7,3,8,0,2] [] [] t130736 = true := by
  dsimp only [t130736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167330_ok]
  decide +kernel
def t130735 : CertTree := (.advance 8 10 t167329)
theorem t130735_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,3,0,9,2] [] [] t130735 = true := by
  dsimp only [t130735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167329_ok]
  decide +kernel
def t130734 : CertTree := (.advance 8 10 t167328)
theorem t130734_ok : checkTreeNode 11 72 11 [1,5,8,4,0,7,3,0,9,2] [] [] t130734 = true := by
  dsimp only [t130734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167328_ok]
  decide +kernel
def t130733 : CertTree := (.advance 3 5 t167327)
theorem t130733_ok : checkTreeNode 11 72 11 [1,5,0,4,7,0,3,9,8,2] [] [] t130733 = true := by
  dsimp only [t130733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167327_ok]
  decide +kernel
def t130732 : CertTree := (.advance 3 5 t167326)
theorem t130732_ok : checkTreeNode 11 72 11 [1,5,0,4,7,9,3,0,8,2] [] [] t130732 = true := by
  dsimp only [t130732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167326_ok]
  decide +kernel
def t130731 : CertTree := (.advance 3 5 t167325)
theorem t130731_ok : checkTreeNode 11 72 11 [1,5,9,4,7,0,3,0,8,2] [] [] t130731 = true := by
  dsimp only [t130731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167325_ok]
  decide +kernel
def t130730 : CertTree := (.conflictDup 4 7 7 10)
theorem t130730_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,3,10,5,2] [] [] t130730 = true := by
  decide +kernel
def t130729 : CertTree := (.conflictDup 2 4 4 6)
theorem t130729_ok : checkTreeNode 11 72 11 [1,0,4,10,8,6,3,0,5,2] [] [] t130729 = true := by
  decide +kernel
def t130728 : CertTree := (.conflictDup 1 3 4 6)
theorem t130728_ok : checkTreeNode 11 72 11 [1,10,4,0,8,6,3,0,5,2] [] [] t130728 = true := by
  decide +kernel
def t130727 : CertTree := (.dual 10000 [(714,p 0x2a520e290610828f1c83122082),(1429,p 0x890838910830e1882)] [])
theorem t130727_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,3,0,5,2] [10] [] t130727 = true := by
  decide +kernel
def t130726 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t130726_ok : checkTreeNode 11 72 11 [1,0,4,8,0,6,3,10,5,2] [] [] t130726 = true := by
  decide +kernel
def t130725 : CertTree := (.branch false t167322 [(1,t167323),(7,t167324)])
theorem t130725_ok : checkTreeNode 11 72 11 [1,0,4,8,10,6,3,0,5,2] [] [] t130725 = true := by
  dsimp only [t130725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167322_ok,t167323_ok,t167324_ok]
  decide +kernel
def t130724 : CertTree := (.advance 0 2 t167321)
theorem t130724_ok : checkTreeNode 11 72 11 [1,10,4,8,0,6,3,0,5,2] [] [] t130724 = true := by
  dsimp only [t130724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167321_ok]
  decide +kernel
def t130723 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t130723_ok : checkTreeNode 11 72 11 [1,0,4,8,0,6,3,0,5,2] [10] [] t130723 = true := by
  decide +kernel
def t130722 : CertTree := (.conflictDup 4 7 7 10)
theorem t130722_ok : checkTreeNode 11 72 11 [1,0,4,9,6,8,3,10,5,2] [] [] t130722 = true := by
  decide +kernel
def t130721 : CertTree := (.conflictDup 0 2 5 7)
theorem t130721_ok : checkTreeNode 11 72 11 [1,10,4,9,6,8,3,0,5,2] [] [] t130721 = true := by
  decide +kernel
def t130720 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t130720_ok : checkTreeNode 11 72 11 [1,0,4,9,6,8,3,0,5,2] [10] [] t130720 = true := by
  decide +kernel
def t130719 : CertTree := (.conflictDup 0 3 6 8)
theorem t130719_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,3,10,5,2] [] [] t130719 = true := by
  decide +kernel
def t130718 : CertTree := (.conflictDup 0 3 5 7)
theorem t130718_ok : checkTreeNode 11 72 11 [1,8,4,0,6,10,3,0,5,2] [] [] t130718 = true := by
  decide +kernel
def t130717 : CertTree := (.branch false t167318 [(5,t167319),(7,t167320)])
theorem t130717_ok : checkTreeNode 11 72 11 [1,8,4,10,6,0,3,0,5,2] [] [] t130717 = true := by
  dsimp only [t130717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167318_ok,t167319_ok,t167320_ok]
  decide +kernel
def t130716 : CertTree := (.branch false t167314 [(3,t167315),(5,t167316),(7,t167317)])
theorem t130716_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,3,0,5,2] [10] [] t130716 = true := by
  dsimp only [t130716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167314_ok,t167315_ok,t167316_ok,t167317_ok]
  decide +kernel
def t130715 : CertTree := (.advance 5 7 t167313)
theorem t130715_ok : checkTreeNode 11 72 11 [1,0,4,6,9,8,3,0,5,2] [] [] t130715 = true := by
  dsimp only [t130715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167313_ok]
  decide +kernel
def t130714 : CertTree := (.branch false t167310 [(1,t167311),(7,t167312)])
theorem t130714_ok : checkTreeNode 11 72 11 [1,0,4,6,8,9,3,0,5,2] [] [] t130714 = true := by
  dsimp only [t130714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167310_ok,t167311_ok,t167312_ok]
  decide +kernel
def t130713 : CertTree := (.branch false t167306 [(4,t167307),(5,t167308),(7,t167309)])
theorem t130713_ok : checkTreeNode 11 72 11 [1,8,4,6,0,0,3,0,5,2] [] [] t130713 = true := by
  dsimp only [t130713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167306_ok,t167307_ok,t167308_ok,t167309_ok]
  decide +kernel
def t91096 : CertTree := (.advance 6 8 t130761)
theorem t91096_ok : checkTreeNode 11 72 10 [1,0,5,4,0,0,3,7,6,2] [] [] t91096 = true := by
  dsimp only [t91096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130761_ok]
  decide +kernel
def t91095 : CertTree := (.advance 5 7 t130760)
theorem t91095_ok : checkTreeNode 11 72 10 [1,0,5,4,0,7,3,0,6,2] [] [] t91095 = true := by
  dsimp only [t91095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130760_ok]
  decide +kernel
def t91094 : CertTree := (.branch false t130756 [(1,t130757),(5,t130758),(7,t130759)])
theorem t91094_ok : checkTreeNode 11 72 10 [1,0,5,4,7,0,3,0,6,2] [] [] t91094 = true := by
  dsimp only [t91094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130756_ok,t130757_ok,t130758_ok,t130759_ok]
  decide +kernel
def t91093 : CertTree := (.branch false t130752 [(2,t130753),(4,t130754),(5,t130755)])
theorem t91093_ok : checkTreeNode 11 72 10 [1,5,0,4,0,0,3,8,7,2] [] [] t91093 = true := by
  dsimp only [t91093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130752_ok,t130753_ok,t130754_ok,t130755_ok]
  decide +kernel
def t91092 : CertTree := (.branch false t130748 [(2,t130749),(4,t130750),(7,t130751)])
theorem t91092_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,3,0,7,2] [] [] t91092 = true := by
  dsimp only [t91092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130748_ok,t130749_ok,t130750_ok,t130751_ok]
  decide +kernel
def t91091 : CertTree := (.branch false t130744 [(2,t130745),(5,t130746),(7,t130747)])
theorem t91091_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,3,0,7,2] [] [] t91091 = true := by
  dsimp only [t91091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130744_ok,t130745_ok,t130746_ok,t130747_ok]
  decide +kernel
def t91090 : CertTree := (.branch false t130740 [(4,t130741),(5,t130742),(7,t130743)])
theorem t91090_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,3,0,7,2] [] [] t91090 = true := by
  dsimp only [t91090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130740_ok,t130741_ok,t130742_ok,t130743_ok]
  decide +kernel
def t91089 : CertTree := (.conflictDup 5 7 8 10)
theorem t91089_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,3,7,9,2] [] [] t91089 = true := by
  decide +kernel
def t91088 : CertTree := (.advance 6 8 t130739)
theorem t91088_ok : checkTreeNode 11 72 10 [1,5,0,4,9,8,3,7,0,2] [] [] t91088 = true := by
  dsimp only [t91088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130739_ok]
  decide +kernel
def t91087 : CertTree := (.conflictDup 1 4 5 8)
theorem t91087_ok : checkTreeNode 11 72 10 [1,5,9,4,0,8,3,7,0,2] [] [] t91087 = true := by
  decide +kernel
def t91086 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91086_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,3,7,0,2] [9] [] t91086 = true := by
  decide +kernel
def t91085 : CertTree := (.advance 6 8 t130738)
theorem t91085_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,3,7,9,2] [] [] t91085 = true := by
  dsimp only [t91085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130738_ok]
  decide +kernel
def t91084 : CertTree := (.conflictDup 3 5 5 7)
theorem t91084_ok : checkTreeNode 11 72 10 [1,5,0,4,8,9,3,7,0,2] [] [] t91084 = true := by
  decide +kernel
def t91083 : CertTree := (.advance 6 8 t130737)
theorem t91083_ok : checkTreeNode 11 72 10 [1,5,9,4,8,0,3,7,0,2] [] [] t91083 = true := by
  dsimp only [t91083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130737_ok]
  decide +kernel
def t91082 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91082_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,3,7,0,2] [9] [] t91082 = true := by
  decide +kernel
def t91081 : CertTree := (.conflictDup 0 4 7 10)
theorem t91081_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,3,7,9,2] [] [] t91081 = true := by
  decide +kernel
def t91080 : CertTree := (.conflictDup 2 4 5 7)
theorem t91080_ok : checkTreeNode 11 72 10 [1,5,8,4,0,9,3,7,0,2] [] [] t91080 = true := by
  decide +kernel
def t91079 : CertTree := (.conflictDup 1 3 3 5)
theorem t91079_ok : checkTreeNode 11 72 10 [1,5,8,4,9,0,3,7,0,2] [] [] t91079 = true := by
  decide +kernel
def t91078 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t91078_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,3,7,0,2] [9] [] t91078 = true := by
  decide +kernel
def t91077 : CertTree := (.conflictDup 6 8 8 10)
theorem t91077_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,3,8,9,2] [] [] t91077 = true := by
  decide +kernel
def t91076 : CertTree := (.advance 5 7 t130736)
theorem t91076_ok : checkTreeNode 11 72 10 [1,5,0,4,9,7,3,8,0,2] [] [] t91076 = true := by
  dsimp only [t91076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130736_ok]
  decide +kernel
def t91075 : CertTree := (.conflictDup 1 4 5 8)
theorem t91075_ok : checkTreeNode 11 72 10 [1,5,9,4,0,7,3,8,0,2] [] [] t91075 = true := by
  decide +kernel
def t91074 : CertTree := (.dual 10004 [(179,p 0x54a4a0524e292622394834518828c2),(535,p 0x54a4a0524e29262239482c418820c2),(179,p 0x2a525029271e31482c418820c2),(536,p 0x2a525029271e314824418820c2)] [])
theorem t91074_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,3,8,0,2] [9] [] t91074 = true := by
  decide +kernel
def t91073 : CertTree := (.advance 5 7 t130735)
theorem t91073_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,3,0,9,2] [] [] t91073 = true := by
  dsimp only [t91073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130735_ok]
  decide +kernel
def t91072 : CertTree := (.conflictDup 3 5 6 8)
theorem t91072_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,3,9,0,2] [] [] t91072 = true := by
  decide +kernel
def t91071 : CertTree := (.conflictDup 1 4 4 7)
theorem t91071_ok : checkTreeNode 11 72 10 [1,5,9,4,8,7,3,0,0,2] [] [] t91071 = true := by
  decide +kernel
def t91070 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t91070_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,3,0,0,2] [9] [] t91070 = true := by
  decide +kernel
def t91069 : CertTree := (.advance 5 7 t130734)
theorem t91069_ok : checkTreeNode 11 72 10 [1,5,8,4,0,7,3,0,9,2] [] [] t91069 = true := by
  dsimp only [t91069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130734_ok]
  decide +kernel
def t91068 : CertTree := (.conflictDup 2 4 6 8)
theorem t91068_ok : checkTreeNode 11 72 10 [1,5,8,4,0,7,3,9,0,2] [] [] t91068 = true := by
  decide +kernel
def t91067 : CertTree := (.conflictDup 1 3 3 5)
theorem t91067_ok : checkTreeNode 11 72 10 [1,5,8,4,9,7,3,0,0,2] [] [] t91067 = true := by
  decide +kernel
def t91066 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t91066_ok : checkTreeNode 11 72 10 [1,5,8,4,0,7,3,0,0,2] [9] [] t91066 = true := by
  decide +kernel
def t91065 : CertTree := (.advance 8 10 t130733)
theorem t91065_ok : checkTreeNode 11 72 10 [1,5,0,4,7,0,3,9,8,2] [] [] t91065 = true := by
  dsimp only [t91065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130733_ok]
  decide +kernel
def t91064 : CertTree := (.advance 8 10 t130732)
theorem t91064_ok : checkTreeNode 11 72 10 [1,5,0,4,7,9,3,0,8,2] [] [] t91064 = true := by
  dsimp only [t91064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130732_ok]
  decide +kernel
def t91063 : CertTree := (.advance 8 10 t130731)
theorem t91063_ok : checkTreeNode 11 72 10 [1,5,9,4,7,0,3,0,8,2] [] [] t91063 = true := by
  dsimp only [t91063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130731_ok]
  decide +kernel
def t91062 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t91062_ok : checkTreeNode 11 72 10 [1,5,0,4,7,0,3,0,8,2] [9] [] t91062 = true := by
  decide +kernel
def t91061 : CertTree := (.branch false t130727 [(1,t130728),(3,t130729),(7,t130730)])
theorem t91061_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,3,0,5,2] [] [] t91061 = true := by
  dsimp only [t91061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130727_ok,t130728_ok,t130729_ok,t130730_ok]
  decide +kernel
def t91060 : CertTree := (.branch false t130723 [(1,t130724),(4,t130725),(7,t130726)])
theorem t91060_ok : checkTreeNode 11 72 10 [1,0,4,8,0,6,3,0,5,2] [] [] t91060 = true := by
  dsimp only [t91060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130723_ok,t130724_ok,t130725_ok,t130726_ok]
  decide +kernel
def t91059 : CertTree := (.conflictDup 4 6 7 10)
theorem t91059_ok : checkTreeNode 11 72 10 [1,0,4,0,6,9,3,8,5,2] [] [] t91059 = true := by
  decide +kernel
def t91058 : CertTree := (.conflictDup 3 5 7 10)
theorem t91058_ok : checkTreeNode 11 72 10 [1,0,4,9,6,0,3,8,5,2] [] [] t91058 = true := by
  decide +kernel
def t91057 : CertTree := (.conflictDup 1 3 7 9)
theorem t91057_ok : checkTreeNode 11 72 10 [1,9,4,0,6,0,3,8,5,2] [] [] t91057 = true := by
  decide +kernel
def t91056 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91056_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,3,8,5,2] [9] [] t91056 = true := by
  decide +kernel
def t91055 : CertTree := (.conflictDup 4 6 7 9)
theorem t91055_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,3,9,5,2] [] [] t91055 = true := by
  decide +kernel
def t91054 : CertTree := (.branch false t130720 [(1,t130721),(7,t130722)])
theorem t91054_ok : checkTreeNode 11 72 10 [1,0,4,9,6,8,3,0,5,2] [] [] t91054 = true := by
  dsimp only [t91054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130720_ok,t130721_ok,t130722_ok]
  decide +kernel
def t91053 : CertTree := (.conflictDup 0 3 4 6)
theorem t91053_ok : checkTreeNode 11 72 10 [1,9,4,0,6,8,3,0,5,2] [] [] t91053 = true := by
  decide +kernel
def t91052 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t91052_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,3,0,5,2] [9] [] t91052 = true := by
  decide +kernel
def t91051 : CertTree := (.conflictDup 3 5 7 9)
theorem t91051_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,3,9,5,2] [] [] t91051 = true := by
  decide +kernel
def t91050 : CertTree := (.conflictDup 2 4 5 7)
theorem t91050_ok : checkTreeNode 11 72 10 [1,0,4,8,6,9,3,0,5,2] [] [] t91050 = true := by
  decide +kernel
def t91049 : CertTree := (.conflictDup 0 3 3 5)
theorem t91049_ok : checkTreeNode 11 72 10 [1,9,4,8,6,0,3,0,5,2] [] [] t91049 = true := by
  decide +kernel
def t91048 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91048_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,3,0,5,2] [9] [] t91048 = true := by
  decide +kernel
def t91047 : CertTree := (.branch false t130716 [(3,t130717),(5,t130718),(7,t130719)])
theorem t91047_ok : checkTreeNode 11 72 10 [1,8,4,0,6,0,3,0,5,2] [] [] t91047 = true := by
  dsimp only [t91047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130716_ok,t130717_ok,t130718_ok,t130719_ok]
  decide +kernel
def t91046 : CertTree := (.dual 10003 [(53,p 0x1e39481ca31a3082),(263,p 0x1e314818a3122082),(1000,p 0x1e314814a3122082),(263,p 0x1a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t91046_ok : checkTreeNode 11 72 10 [1,0,4,6,0,9,3,8,5,2] [] [] t91046 = true := by
  decide +kernel
def t91045 : CertTree := (.conflictDup 3 5 7 10)
theorem t91045_ok : checkTreeNode 11 72 10 [1,0,4,6,9,0,3,8,5,2] [] [] t91045 = true := by
  decide +kernel
def t91044 : CertTree := (.conflictDup 1 3 7 9)
theorem t91044_ok : checkTreeNode 11 72 10 [1,9,4,6,0,0,3,8,5,2] [] [] t91044 = true := by
  decide +kernel
def t91043 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t91043_ok : checkTreeNode 11 72 10 [1,0,4,6,0,0,3,8,5,2] [9] [] t91043 = true := by
  decide +kernel
def t91042 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t91042_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,3,9,5,2] [] [] t91042 = true := by
  decide +kernel
def t91041 : CertTree := (.advance 2 4 t130715)
theorem t91041_ok : checkTreeNode 11 72 10 [1,0,4,6,9,8,3,0,5,2] [] [] t91041 = true := by
  dsimp only [t91041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130715_ok]
  decide +kernel
def t91040 : CertTree := (.conflictDup 0 2 2 4)
theorem t91040_ok : checkTreeNode 11 72 10 [1,9,4,6,0,8,3,0,5,2] [] [] t91040 = true := by
  decide +kernel
def t91039 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t91039_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,3,0,5,2] [9] [] t91039 = true := by
  decide +kernel
def t91038 : CertTree := (.conflictDup 3 5 7 9)
theorem t91038_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,3,9,5,2] [] [] t91038 = true := by
  decide +kernel
def t91037 : CertTree := (.advance 2 4 t130714)
theorem t91037_ok : checkTreeNode 11 72 10 [1,0,4,6,8,9,3,0,5,2] [] [] t91037 = true := by
  dsimp only [t91037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130714_ok]
  decide +kernel
def t91036 : CertTree := (.conflictDup 0 3 3 5)
theorem t91036_ok : checkTreeNode 11 72 10 [1,9,4,6,8,0,3,0,5,2] [] [] t91036 = true := by
  decide +kernel
def t91035 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t91035_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,3,0,5,2] [9] [] t91035 = true := by
  decide +kernel
def t91034 : CertTree := (.advance 2 4 t130713)
theorem t91034_ok : checkTreeNode 11 72 10 [1,8,4,6,0,0,3,0,5,2] [] [] t91034 = true := by
  dsimp only [t91034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130713_ok]
  decide +kernel
def t55000 : CertTree := (.advance 2 4 t91096)
theorem t55000_ok : checkTreeNode 11 72 9 [1,0,5,4,0,0,3,7,6,2] [] [] t55000 = true := by
  dsimp only [t55000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91096_ok]
  decide +kernel
def t54999 : CertTree := (.advance 2 4 t91095)
theorem t54999_ok : checkTreeNode 11 72 9 [1,0,5,4,0,7,3,0,6,2] [] [] t54999 = true := by
  dsimp only [t54999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91095_ok]
  decide +kernel
def t54998 : CertTree := (.advance 2 4 t91094)
theorem t54998_ok : checkTreeNode 11 72 9 [1,0,5,4,7,0,3,0,6,2] [] [] t54998 = true := by
  dsimp only [t54998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91094_ok]
  decide +kernel
def t54997 : CertTree := (.advance 8 10 t91093)
theorem t54997_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,3,8,7,2] [] [] t54997 = true := by
  dsimp only [t54997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91093_ok]
  decide +kernel
def t54996 : CertTree := (.advance 8 10 t91092)
theorem t54996_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,3,0,7,2] [] [] t54996 = true := by
  dsimp only [t54996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91092_ok]
  decide +kernel
def t54995 : CertTree := (.advance 8 10 t91091)
theorem t54995_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,3,0,7,2] [] [] t54995 = true := by
  dsimp only [t54995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91091_ok]
  decide +kernel
def t54994 : CertTree := (.advance 8 10 t91090)
theorem t54994_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,3,0,7,2] [] [] t54994 = true := by
  dsimp only [t54994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91090_ok]
  decide +kernel
def t54993 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t54993_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,3,0,7,2] [8] [] t54993 = true := by
  decide +kernel
def t54992 : CertTree := (.conflictDup 6 8 8 10)
theorem t54992_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,3,7,8,2] [] [] t54992 = true := by
  decide +kernel
def t54991 : CertTree := (.branch false t91086 [(2,t91087),(4,t91088),(8,t91089)])
theorem t54991_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,3,7,0,2] [] [] t54991 = true := by
  dsimp only [t54991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91086_ok,t91087_ok,t91088_ok,t91089_ok]
  decide +kernel
def t54990 : CertTree := (.branch false t91082 [(2,t91083),(5,t91084),(8,t91085)])
theorem t54990_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,3,7,0,2] [] [] t54990 = true := by
  dsimp only [t54990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91082_ok,t91083_ok,t91084_ok,t91085_ok]
  decide +kernel
def t54989 : CertTree := (.branch false t91078 [(4,t91079),(5,t91080),(8,t91081)])
theorem t54989_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,3,7,0,2] [] [] t54989 = true := by
  dsimp only [t54989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91078_ok,t91079_ok,t91080_ok,t91081_ok]
  decide +kernel
def t54988 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t54988_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,3,7,0,2] [8] [] t54988 = true := by
  decide +kernel
def t54987 : CertTree := (.conflictDup 5 7 8 10)
theorem t54987_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,3,0,8,2] [] [] t54987 = true := by
  decide +kernel
def t54986 : CertTree := (.branch false t91074 [(2,t91075),(4,t91076),(8,t91077)])
theorem t54986_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,3,8,0,2] [] [] t54986 = true := by
  dsimp only [t54986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91074_ok,t91075_ok,t91076_ok,t91077_ok]
  decide +kernel
def t54985 : CertTree := (.branch false t91070 [(2,t91071),(7,t91072),(8,t91073)])
theorem t54985_ok : checkTreeNode 11 72 9 [1,5,0,4,8,7,3,0,0,2] [] [] t54985 = true := by
  dsimp only [t54985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91070_ok,t91071_ok,t91072_ok,t91073_ok]
  decide +kernel
def t54984 : CertTree := (.branch false t91066 [(4,t91067),(7,t91068),(8,t91069)])
theorem t54984_ok : checkTreeNode 11 72 9 [1,5,8,4,0,7,3,0,0,2] [] [] t54984 = true := by
  dsimp only [t54984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91066_ok,t91067_ok,t91068_ok,t91069_ok]
  decide +kernel
def t54983 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t54983_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,3,0,0,2] [8] [] t54983 = true := by
  decide +kernel
def t54982 : CertTree := (.branch false t91062 [(2,t91063),(5,t91064),(7,t91065)])
theorem t54982_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,3,0,8,2] [] [] t54982 = true := by
  dsimp only [t54982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91062_ok,t91063_ok,t91064_ok,t91065_ok]
  decide +kernel
def t54981 : CertTree := (.conflictDup 3 5 6 8)
theorem t54981_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,3,8,0,2] [] [] t54981 = true := by
  decide +kernel
def t54980 : CertTree := (.conflictDup 3 5 5 7)
theorem t54980_ok : checkTreeNode 11 72 9 [1,5,0,4,7,8,3,0,0,2] [] [] t54980 = true := by
  decide +kernel
def t54979 : CertTree := (.dual 6 [(1,p 0xaaa520e3c73143988)] [])
theorem t54979_ok : checkTreeNode 11 72 9 [1,5,8,4,7,0,3,0,0,2] [] [] t54979 = true := by
  decide +kernel
def t54978 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t54978_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,3,0,0,2] [8] [] t54978 = true := by
  decide +kernel
def t54977 : CertTree := (.dual 10000 [(1250,p 0x3cd1483122082),(208,p 0x3c910830e1882),(417,p 0x34910830e1882)] [])
theorem t54977_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,3,8,5,2] [] [] t54977 = true := by
  decide +kernel
def t54976 : CertTree := (.advance 5 7 t91061)
theorem t54976_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,3,0,5,2] [] [] t54976 = true := by
  dsimp only [t54976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91061_ok]
  decide +kernel
def t54975 : CertTree := (.advance 5 7 t91060)
theorem t54975_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,3,0,5,2] [] [] t54975 = true := by
  dsimp only [t54975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91060_ok]
  decide +kernel
def t54974 : CertTree := (.conflictDup 0 2 5 7)
theorem t54974_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,3,0,5,2] [] [] t54974 = true := by
  decide +kernel
def t54973 : CertTree := (.dual 10000 [(1250,p 0x54a41c420c3cd1483122082),(208,p 0x2a420e3c910830e1882),(417,p 0x421034910830e1882)] [])
theorem t54973_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,3,0,5,2] [8] [] t54973 = true := by
  decide +kernel
def t54972 : CertTree := (.branch false t91056 [(1,t91057),(3,t91058),(5,t91059)])
theorem t54972_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,3,8,5,2] [] [] t54972 = true := by
  dsimp only [t54972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91056_ok,t91057_ok,t91058_ok,t91059_ok]
  decide +kernel
def t54971 : CertTree := (.branch false t91052 [(1,t91053),(3,t91054),(7,t91055)])
theorem t54971_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,3,0,5,2] [] [] t54971 = true := by
  dsimp only [t54971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91052_ok,t91053_ok,t91054_ok,t91055_ok]
  decide +kernel
def t54970 : CertTree := (.branch false t91048 [(1,t91049),(5,t91050),(7,t91051)])
theorem t54970_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,3,0,5,2] [] [] t54970 = true := by
  dsimp only [t54970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91048_ok,t91049_ok,t91050_ok,t91051_ok]
  decide +kernel
def t54969 : CertTree := (.advance 0 2 t91047)
theorem t54969_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,3,0,5,2] [] [] t54969 = true := by
  dsimp only [t54969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91047_ok]
  decide +kernel
def t54968 : CertTree := (.dual 10000 [(833,p 0x54a41c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t54968_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,3,0,5,2] [8] [] t54968 = true := by
  decide +kernel
def t54967 : CertTree := (.branch false t91043 [(1,t91044),(4,t91045),(5,t91046)])
theorem t54967_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,3,8,5,2] [] [] t54967 = true := by
  dsimp only [t54967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91043_ok,t91044_ok,t91045_ok,t91046_ok]
  decide +kernel
def t54966 : CertTree := (.branch false t91039 [(1,t91040),(4,t91041),(7,t91042)])
theorem t54966_ok : checkTreeNode 11 72 9 [1,0,4,6,0,8,3,0,5,2] [] [] t54966 = true := by
  dsimp only [t54966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91039_ok,t91040_ok,t91041_ok,t91042_ok]
  decide +kernel
def t54965 : CertTree := (.branch false t91035 [(1,t91036),(5,t91037),(7,t91038)])
theorem t54965_ok : checkTreeNode 11 72 9 [1,0,4,6,8,0,3,0,5,2] [] [] t54965 = true := by
  dsimp only [t54965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91035_ok,t91036_ok,t91037_ok,t91038_ok]
  decide +kernel
def t54964 : CertTree := (.advance 0 2 t91034)
theorem t54964_ok : checkTreeNode 11 72 9 [1,8,4,6,0,0,3,0,5,2] [] [] t54964 = true := by
  dsimp only [t54964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91034_ok]
  decide +kernel
def t54963 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t54963_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,3,0,5,2] [8] [] t54963 = true := by
  decide +kernel
def t28339 : CertTree := (.advance 8 10 t55000)
theorem t28339_ok : checkTreeNode 11 72 8 [1,0,5,4,0,0,3,7,6,2] [] [] t28339 = true := by
  dsimp only [t28339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55000_ok]
  decide +kernel
def t28338 : CertTree := (.advance 8 10 t54999)
theorem t28338_ok : checkTreeNode 11 72 8 [1,0,5,4,0,7,3,0,6,2] [] [] t28338 = true := by
  dsimp only [t28338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54999_ok]
  decide +kernel
def t28337 : CertTree := (.advance 8 10 t54998)
theorem t28337_ok : checkTreeNode 11 72 8 [1,0,5,4,7,0,3,0,6,2] [] [] t28337 = true := by
  dsimp only [t28337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54998_ok]
  decide +kernel
def t28336 : CertTree := (.conflictDup 0 2 8 10)
theorem t28336_ok : checkTreeNode 11 72 8 [1,7,5,4,0,0,3,0,6,2] [] [] t28336 = true := by
  decide +kernel
def t28335 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t28335_ok : checkTreeNode 11 72 8 [1,0,5,4,0,0,3,0,6,2] [7] [] t28335 = true := by
  decide +kernel
def t28334 : CertTree := (.conflictDup 2 4 8 10)
theorem t28334_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,3,0,7,2] [] [] t28334 = true := by
  decide +kernel
def t28333 : CertTree := (.conflictDup 3 5 6 8)
theorem t28333_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,3,7,0,2] [] [] t28333 = true := by
  decide +kernel
def t28332 : CertTree := (.conflictDup 3 5 5 7)
theorem t28332_ok : checkTreeNode 11 72 8 [1,0,5,4,6,7,3,0,0,2] [] [] t28332 = true := by
  decide +kernel
def t28331 : CertTree := (.dual 10000 [(833,p 0xaaa520e4483143988),(834,p 0x55521071e398a)] [])
theorem t28331_ok : checkTreeNode 11 72 8 [1,7,5,4,6,0,3,0,0,2] [] [] t28331 = true := by
  decide +kernel
def t28330 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t28330_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,3,0,0,2] [7] [] t28330 = true := by
  decide +kernel
def t28329 : CertTree := (.branch false t54993 [(2,t54994),(4,t54995),(5,t54996),(7,t54997)])
theorem t28329_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,3,0,7,2] [] [] t28329 = true := by
  dsimp only [t28329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54993_ok,t54994_ok,t54995_ok,t54996_ok,t54997_ok]
  decide +kernel
def t28328 : CertTree := (.branch false t54988 [(2,t54989),(4,t54990),(5,t54991),(8,t54992)])
theorem t28328_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,3,7,0,2] [] [] t28328 = true := by
  dsimp only [t28328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54988_ok,t54989_ok,t54990_ok,t54991_ok,t54992_ok]
  decide +kernel
def t28327 : CertTree := (.branch false t54983 [(2,t54984),(4,t54985),(7,t54986),(8,t54987)])
theorem t28327_ok : checkTreeNode 11 72 8 [1,5,0,4,0,7,3,0,0,2] [] [] t28327 = true := by
  dsimp only [t28327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54983_ok,t54984_ok,t54985_ok,t54986_ok,t54987_ok]
  decide +kernel
def t28326 : CertTree := (.branch false t54978 [(2,t54979),(5,t54980),(7,t54981),(8,t54982)])
theorem t28326_ok : checkTreeNode 11 72 8 [1,5,0,4,7,0,3,0,0,2] [] [] t28326 = true := by
  dsimp only [t28326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54978_ok,t54979_ok,t54980_ok,t54981_ok,t54982_ok]
  decide +kernel
def t28325 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t28325_ok : checkTreeNode 11 72 8 [1,5,7,4,0,0,3,0,0,2] [] [] t28325 = true := by
  decide +kernel
def t28324 : CertTree := (.dual 10003 [(714,p 0x1554a41c89e39482c418820c2),(715,p 0x1554a41c89e31482c418820c2),(714,p 0x29291a294a)] [])
theorem t28324_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,3,0,0,2] [7] [] t28324 = true := by
  decide +kernel
def t28323 : CertTree := (.branch false t54973 [(1,t54974),(3,t54975),(4,t54976),(7,t54977)])
theorem t28323_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,3,0,5,2] [] [] t28323 = true := by
  dsimp only [t28323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54973_ok,t54974_ok,t54975_ok,t54976_ok,t54977_ok]
  decide +kernel
def t28322 : CertTree := (.branch false t54968 [(1,t54969),(3,t54970),(5,t54971),(7,t54972)])
theorem t28322_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,3,0,5,2] [] [] t28322 = true := by
  dsimp only [t28322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54968_ok,t54969_ok,t54970_ok,t54971_ok,t54972_ok]
  decide +kernel
def t28321 : CertTree := (.branch false t54963 [(1,t54964),(4,t54965),(5,t54966),(7,t54967)])
theorem t28321_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,3,0,5,2] [] [] t28321 = true := by
  dsimp only [t28321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54963_ok,t54964_ok,t54965_ok,t54966_ok,t54967_ok]
  decide +kernel
def t11776 : CertTree := (.branch false t28335 [(1,t28336),(4,t28337),(5,t28338),(7,t28339)])
theorem t11776_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,3,0,6,2] [] [] t11776 = true := by
  dsimp only [t11776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28335_ok,t28336_ok,t28337_ok,t28338_ok,t28339_ok]
  decide +kernel
def t11775 : CertTree := (.conflictDup 2 4 6 8)
theorem t11775_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,3,6,0,2] [] [] t11775 = true := by
  decide +kernel
def t11774 : CertTree := (.conflictDup 2 4 5 7)
theorem t11774_ok : checkTreeNode 11 72 7 [1,0,5,4,0,6,3,0,0,2] [] [] t11774 = true := by
  decide +kernel
def t11773 : CertTree := (.branch false t28330 [(1,t28331),(5,t28332),(7,t28333),(8,t28334)])
theorem t11773_ok : checkTreeNode 11 72 7 [1,0,5,4,6,0,3,0,0,2] [] [] t11773 = true := by
  dsimp only [t11773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28330_ok,t28331_ok,t28332_ok,t28333_ok,t28334_ok]
  decide +kernel
def t11772 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t11772_ok : checkTreeNode 11 72 7 [1,6,5,4,0,0,3,0,0,2] [] [] t11772 = true := by
  decide +kernel
def t11771 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11771_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,3,0,0,2] [6] [] t11771 = true := by
  decide +kernel
def t11770 : CertTree := (.branch false t28324 [(2,t28325),(4,t28326),(5,t28327),(7,t28328),(8,t28329)])
theorem t11770_ok : checkTreeNode 11 72 7 [1,5,0,4,0,0,3,0,0,2] [] [] t11770 = true := by
  dsimp only [t11770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28324_ok,t28325_ok,t28326_ok,t28327_ok,t28328_ok,t28329_ok]
  decide +kernel
def t11769 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t11769_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,3,6,5,2] [] [] t11769 = true := by
  decide +kernel
def t11768 : CertTree := (.advance 8 10 t28323)
theorem t11768_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,3,0,5,2] [] [] t11768 = true := by
  dsimp only [t11768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28323_ok]
  decide +kernel
def t11767 : CertTree := (.advance 8 10 t28322)
theorem t11767_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,3,0,5,2] [] [] t11767 = true := by
  dsimp only [t11767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28322_ok]
  decide +kernel
def t11766 : CertTree := (.advance 8 10 t28321)
theorem t11766_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,3,0,5,2] [] [] t11766 = true := by
  dsimp only [t11766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28321_ok]
  decide +kernel
def t11765 : CertTree := (.conflictDup 0 2 8 10)
theorem t11765_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,3,0,5,2] [] [] t11765 = true := by
  decide +kernel
def t11764 : CertTree := (.dual 10001 [(161,p 0xa94839544f1883162882),(968,p 0xa9483913cd1483122082),(323,p 0xa92838f3cb10830e1882),(322,p 0x3cb10840a1082),(161,p 0x34b10840a1082),(323,p 0xd14a50a1082)] [])
theorem t11764_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,3,0,5,2] [6] [] t11764 = true := by
  decide +kernel
def t3720 : CertTree := (.branch false t11771 [(1,t11772),(4,t11773),(5,t11774),(7,t11775),(8,t11776)])
theorem t3720_ok : checkTreeNode 11 72 6 [1,0,5,4,0,0,3,0,0,2] [] [] t3720 = true := by
  dsimp only [t3720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11771_ok,t11772_ok,t11773_ok,t11774_ok,t11775_ok,t11776_ok]
  decide +kernel
def t3719 : CertTree := (.advance 0 2 t11770)
theorem t3719_ok : checkTreeNode 11 72 6 [1,5,0,4,0,0,3,0,0,2] [] [] t3719 = true := by
  dsimp only [t3719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11770_ok]
  decide +kernel
def t3718 : CertTree := (.dual 10002 [(1364,p 0x2aa9483913c62905922082),(454,p 0x2a42103c629438a1082),(455,p 0x14948d14a50a1082)] [])
theorem t3718_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,3,0,0,2] [5] [] t3718 = true := by
  decide +kernel
def t3717 : CertTree := (.branch false t11764 [(1,t11765),(3,t11766),(4,t11767),(5,t11768),(7,t11769)])
theorem t3717_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,3,0,5,2] [] [] t3717 = true := by
  dsimp only [t3717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11764_ok,t11765_ok,t11766_ok,t11767_ok,t11768_ok,t11769_ok]
  decide +kernel
end Pure11L72
