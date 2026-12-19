import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230343 : CertTree := (.conflictDup 0 4 6 9)
theorem t230343_ok : checkTreeNode 11 72 19 [1,9,2,15,6,8,5,18,4,3] [16] [] t230343 = true := by
  decide +kernel
def t230342 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230342_ok : checkTreeNode 11 72 19 [1,9,2,15,6,8,5,0,4,3] [18,16] [] t230342 = true := by
  decide +kernel
def t230341 : CertTree := (.conflictDup 2 5 7 9)
theorem t230341_ok : checkTreeNode 11 72 19 [1,9,2,15,5,8,6,18,4,3] [16] [] t230341 = true := by
  decide +kernel
def t230340 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230340_ok : checkTreeNode 11 72 19 [1,9,2,15,5,8,6,0,4,3] [18,16] [] t230340 = true := by
  decide +kernel
def t229874 : CertTree := (.branch false t230342 [(7,t230343)])
theorem t229874_ok : checkTreeNode 11 72 18 [1,9,2,15,6,8,5,0,4,3] [16] [] t229874 = true := by
  dsimp only [t229874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230342_ok,t230343_ok]
  decide +kernel
def t229873 : CertTree := (.conflictDup 3 5 7 10)
theorem t229873_ok : checkTreeNode 11 72 18 [1,9,2,17,6,8,5,16,4,3] [15] [] t229873 = true := by
  decide +kernel
def t229872 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229872_ok : checkTreeNode 11 72 18 [1,9,2,0,6,8,5,16,4,3] [17,15] [] t229872 = true := by
  decide +kernel
def t229871 : CertTree := (.conflictDup 2 5 7 10)
theorem t229871_ok : checkTreeNode 11 72 18 [1,9,2,16,6,8,5,17,4,3] [15] [] t229871 = true := by
  decide +kernel
def t229870 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229870_ok : checkTreeNode 11 72 18 [1,9,2,16,6,8,5,0,4,3] [17,15] [] t229870 = true := by
  decide +kernel
def t229869 : CertTree := (.branch false t230340 [(7,t230341)])
theorem t229869_ok : checkTreeNode 11 72 18 [1,9,2,15,5,8,6,0,4,3] [16] [] t229869 = true := by
  dsimp only [t229869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230340_ok,t230341_ok]
  decide +kernel
def t229868 : CertTree := (.conflictDup 0 4 6 10)
theorem t229868_ok : checkTreeNode 11 72 18 [1,9,2,17,5,8,6,16,4,3] [15] [] t229868 = true := by
  decide +kernel
def t229867 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229867_ok : checkTreeNode 11 72 18 [1,9,2,0,5,8,6,16,4,3] [17,15] [] t229867 = true := by
  decide +kernel
def t229866 : CertTree := (.conflictDup 3 5 7 9)
theorem t229866_ok : checkTreeNode 11 72 18 [1,9,2,16,5,8,6,17,4,3] [15] [] t229866 = true := by
  decide +kernel
def t229865 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229865_ok : checkTreeNode 11 72 18 [1,9,2,16,5,8,6,0,4,3] [17,15] [] t229865 = true := by
  decide +kernel
def t228560 : CertTree := (.conflictDup 2 5 7 10)
theorem t228560_ok : checkTreeNode 11 72 17 [1,9,2,15,6,8,5,16,4,3] [] [] t228560 = true := by
  decide +kernel
def t228559 : CertTree := (.advance 2 4 t229874)
theorem t228559_ok : checkTreeNode 11 72 17 [1,9,2,15,6,8,5,0,4,3] [16] [] t228559 = true := by
  dsimp only [t228559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229874_ok]
  decide +kernel
def t228558 : CertTree := (.branch false t229872 [(3,t229873)])
theorem t228558_ok : checkTreeNode 11 72 17 [1,9,2,0,6,8,5,16,4,3] [15] [] t228558 = true := by
  dsimp only [t228558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229872_ok,t229873_ok]
  decide +kernel
def t228557 : CertTree := (.branch false t229870 [(7,t229871)])
theorem t228557_ok : checkTreeNode 11 72 17 [1,9,2,16,6,8,5,0,4,3] [15] [] t228557 = true := by
  dsimp only [t228557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229870_ok,t229871_ok]
  decide +kernel
def t228556 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t228556_ok : checkTreeNode 11 72 17 [1,9,2,0,6,8,5,0,4,3] [16,15] [] t228556 = true := by
  decide +kernel
def t228555 : CertTree := (.conflictDup 2 5 7 10)
theorem t228555_ok : checkTreeNode 11 72 17 [1,10,2,6,15,9,5,16,4,3] [] [] t228555 = true := by
  decide +kernel
def t228554 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228554_ok : checkTreeNode 11 72 17 [1,10,2,6,15,9,5,0,4,3] [16] [] t228554 = true := by
  decide +kernel
def t228553 : CertTree := (.conflictDup 2 5 7 10)
theorem t228553_ok : checkTreeNode 11 72 17 [1,10,2,6,15,5,9,16,4,3] [] [] t228553 = true := by
  decide +kernel
def t228552 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228552_ok : checkTreeNode 11 72 17 [1,10,2,6,15,5,9,0,4,3] [16] [] t228552 = true := by
  decide +kernel
def t228551 : CertTree := (.conflictDup 3 5 7 9)
theorem t228551_ok : checkTreeNode 11 72 17 [1,9,2,15,5,8,6,16,4,3] [] [] t228551 = true := by
  decide +kernel
def t228550 : CertTree := (.advance 2 4 t229869)
theorem t228550_ok : checkTreeNode 11 72 17 [1,9,2,15,5,8,6,0,4,3] [16] [] t228550 = true := by
  dsimp only [t228550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229869_ok]
  decide +kernel
def t228549 : CertTree := (.branch false t229867 [(3,t229868)])
theorem t228549_ok : checkTreeNode 11 72 17 [1,9,2,0,5,8,6,16,4,3] [15] [] t228549 = true := by
  dsimp only [t228549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229867_ok,t229868_ok]
  decide +kernel
def t228548 : CertTree := (.branch false t229865 [(7,t229866)])
theorem t228548_ok : checkTreeNode 11 72 17 [1,9,2,16,5,8,6,0,4,3] [15] [] t228548 = true := by
  dsimp only [t228548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229865_ok,t229866_ok]
  decide +kernel
def t228547 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t228547_ok : checkTreeNode 11 72 17 [1,9,2,0,5,8,6,0,4,3] [16,15] [] t228547 = true := by
  decide +kernel
def t225972 : CertTree := (.conflictDup 4 7 7 9)
theorem t225972_ok : checkTreeNode 11 72 16 [1,9,2,0,6,8,5,15,4,3] [] [] t225972 = true := by
  decide +kernel
def t225971 : CertTree := (.branch false t228559 [(7,t228560)])
theorem t225971_ok : checkTreeNode 11 72 16 [1,9,2,15,6,8,5,0,4,3] [] [] t225971 = true := by
  dsimp only [t225971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228559_ok,t228560_ok]
  decide +kernel
def t225970 : CertTree := (.branch false t228556 [(3,t228557),(7,t228558)])
theorem t225970_ok : checkTreeNode 11 72 16 [1,9,2,0,6,8,5,0,4,3] [15] [] t225970 = true := by
  dsimp only [t225970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228556_ok,t228557_ok,t228558_ok]
  decide +kernel
def t225969 : CertTree := (.conflictDup 0 4 7 9)
theorem t225969_ok : checkTreeNode 11 72 16 [1,10,2,6,0,9,5,15,4,3] [] [] t225969 = true := by
  decide +kernel
def t225968 : CertTree := (.branch false t228554 [(7,t228555)])
theorem t225968_ok : checkTreeNode 11 72 16 [1,10,2,6,15,9,5,0,4,3] [] [] t225968 = true := by
  dsimp only [t225968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228554_ok,t228555_ok]
  decide +kernel
def t225967 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t225967_ok : checkTreeNode 11 72 16 [1,10,2,6,0,9,5,0,4,3] [15] [] t225967 = true := by
  decide +kernel
def t225966 : CertTree := (.conflictDup 0 4 7 9)
theorem t225966_ok : checkTreeNode 11 72 16 [1,10,2,6,0,5,9,15,4,3] [] [] t225966 = true := by
  decide +kernel
def t225965 : CertTree := (.branch false t228552 [(7,t228553)])
theorem t225965_ok : checkTreeNode 11 72 16 [1,10,2,6,15,5,9,0,4,3] [] [] t225965 = true := by
  dsimp only [t225965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228552_ok,t228553_ok]
  decide +kernel
def t225964 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t225964_ok : checkTreeNode 11 72 16 [1,10,2,6,0,5,9,0,4,3] [15] [] t225964 = true := by
  decide +kernel
def t225963 : CertTree := (.conflictDup 4 7 7 9)
theorem t225963_ok : checkTreeNode 11 72 16 [1,9,2,0,5,8,6,15,4,3] [] [] t225963 = true := by
  decide +kernel
def t225962 : CertTree := (.branch false t228550 [(7,t228551)])
theorem t225962_ok : checkTreeNode 11 72 16 [1,9,2,15,5,8,6,0,4,3] [] [] t225962 = true := by
  dsimp only [t225962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228550_ok,t228551_ok]
  decide +kernel
def t225961 : CertTree := (.branch false t228547 [(3,t228548),(7,t228549)])
theorem t225961_ok : checkTreeNode 11 72 16 [1,9,2,0,5,8,6,0,4,3] [15] [] t225961 = true := by
  dsimp only [t225961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228547_ok,t228548_ok,t228549_ok]
  decide +kernel
def t220561 : CertTree := (.branch false t225970 [(3,t225971),(7,t225972)])
theorem t220561_ok : checkTreeNode 11 72 15 [1,9,2,0,6,8,5,0,4,3] [] [] t220561 = true := by
  dsimp only [t220561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225970_ok,t225971_ok,t225972_ok]
  decide +kernel
def t220560 : CertTree := (.branch false t225967 [(4,t225968),(7,t225969)])
theorem t220560_ok : checkTreeNode 11 72 15 [1,10,2,6,0,9,5,0,4,3] [] [] t220560 = true := by
  dsimp only [t220560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225967_ok,t225968_ok,t225969_ok]
  decide +kernel
def t220559 : CertTree := (.conflictDup 1 4 7 9)
theorem t220559_ok : checkTreeNode 11 72 15 [1,10,2,6,9,0,5,14,4,3] [] [] t220559 = true := by
  decide +kernel
def t220558 : CertTree := (.conflictDup 0 4 5 7)
theorem t220558_ok : checkTreeNode 11 72 15 [1,10,2,6,9,14,5,0,4,3] [] [] t220558 = true := by
  decide +kernel
def t220557 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t220557_ok : checkTreeNode 11 72 15 [1,10,2,6,9,0,5,0,4,3] [14] [] t220557 = true := by
  decide +kernel
def t220556 : CertTree := (.branch false t225964 [(4,t225965),(7,t225966)])
theorem t220556_ok : checkTreeNode 11 72 15 [1,10,2,6,0,5,9,0,4,3] [] [] t220556 = true := by
  dsimp only [t220556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225964_ok,t225965_ok,t225966_ok]
  decide +kernel
def t220555 : CertTree := (.branch false t225961 [(3,t225962),(7,t225963)])
theorem t220555_ok : checkTreeNode 11 72 15 [1,9,2,0,5,8,6,0,4,3] [] [] t220555 = true := by
  dsimp only [t220555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225961_ok,t225962_ok,t225963_ok]
  decide +kernel
def t208242 : CertTree := (.advance 4 6 t220561)
theorem t208242_ok : checkTreeNode 11 72 14 [1,9,2,0,6,8,5,0,4,3] [] [] t208242 = true := by
  dsimp only [t208242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220561_ok]
  decide +kernel
def t208241 : CertTree := (.conflictDup 4 6 7 10)
theorem t208241_ok : checkTreeNode 11 72 14 [1,8,2,0,6,13,5,12,4,3] [] [] t208241 = true := by
  decide +kernel
def t208240 : CertTree := (.conflictDup 3 5 7 10)
theorem t208240_ok : checkTreeNode 11 72 14 [1,8,2,13,6,0,5,12,4,3] [] [] t208240 = true := by
  decide +kernel
def t208239 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208239_ok : checkTreeNode 11 72 14 [1,8,2,0,6,0,5,12,4,3] [13] [] t208239 = true := by
  decide +kernel
def t208238 : CertTree := (.conflictDup 5 7 7 9)
theorem t208238_ok : checkTreeNode 11 72 14 [1,8,2,0,6,12,5,13,4,3] [] [] t208238 = true := by
  decide +kernel
def t208237 : CertTree := (.conflictDup 1 4 4 7)
theorem t208237_ok : checkTreeNode 11 72 14 [1,8,2,13,6,12,5,0,4,3] [] [] t208237 = true := by
  decide +kernel
def t208236 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t208236_ok : checkTreeNode 11 72 14 [1,8,2,0,6,12,5,0,4,3] [13] [] t208236 = true := by
  decide +kernel
def t208235 : CertTree := (.conflictDup 2 5 7 10)
theorem t208235_ok : checkTreeNode 11 72 14 [1,8,2,12,6,0,5,13,4,3] [] [] t208235 = true := by
  decide +kernel
def t208234 : CertTree := (.conflictDup 3 5 5 7)
theorem t208234_ok : checkTreeNode 11 72 14 [1,8,2,12,6,13,5,0,4,3] [] [] t208234 = true := by
  decide +kernel
def t208233 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t208233_ok : checkTreeNode 11 72 14 [1,8,2,12,6,0,5,0,4,3] [13] [] t208233 = true := by
  decide +kernel
def t208232 : CertTree := (.advance 5 7 t220560)
theorem t208232_ok : checkTreeNode 11 72 14 [1,10,2,6,0,9,5,0,4,3] [] [] t208232 = true := by
  dsimp only [t208232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220560_ok]
  decide +kernel
def t208231 : CertTree := (.branch false t220557 [(5,t220558),(7,t220559)])
theorem t208231_ok : checkTreeNode 11 72 14 [1,10,2,6,9,0,5,0,4,3] [] [] t208231 = true := by
  dsimp only [t208231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220557_ok,t220558_ok,t220559_ok]
  decide +kernel
def t208230 : CertTree := (.advance 5 7 t220556)
theorem t208230_ok : checkTreeNode 11 72 14 [1,10,2,6,0,5,9,0,4,3] [] [] t208230 = true := by
  dsimp only [t208230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220556_ok]
  decide +kernel
def t208229 : CertTree := (.advance 5 7 t220555)
theorem t208229_ok : checkTreeNode 11 72 14 [1,9,2,0,5,8,6,0,4,3] [] [] t208229 = true := by
  dsimp only [t208229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220555_ok]
  decide +kernel
def t208228 : CertTree := (.conflictDup 5 7 7 10)
theorem t208228_ok : checkTreeNode 11 72 14 [1,8,2,0,5,13,6,12,4,3] [] [] t208228 = true := by
  decide +kernel
def t208227 : CertTree := (.conflictDup 3 5 6 8)
theorem t208227_ok : checkTreeNode 11 72 14 [1,8,2,13,5,0,6,12,4,3] [] [] t208227 = true := by
  decide +kernel
def t208226 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208226_ok : checkTreeNode 11 72 14 [1,8,2,0,5,0,6,12,4,3] [13] [] t208226 = true := by
  decide +kernel
def t208225 : CertTree := (.conflictDup 4 6 7 9)
theorem t208225_ok : checkTreeNode 11 72 14 [1,8,2,0,5,12,6,13,4,3] [] [] t208225 = true := by
  decide +kernel
def t208224 : CertTree := (.conflictDup 3 5 5 7)
theorem t208224_ok : checkTreeNode 11 72 14 [1,8,2,13,5,12,6,0,4,3] [] [] t208224 = true := by
  decide +kernel
def t208223 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t208223_ok : checkTreeNode 11 72 14 [1,8,2,0,5,12,6,0,4,3] [13] [] t208223 = true := by
  decide +kernel
def t208222 : CertTree := (.conflictDup 3 5 7 9)
theorem t208222_ok : checkTreeNode 11 72 14 [1,8,2,12,5,0,6,13,4,3] [] [] t208222 = true := by
  decide +kernel
def t208221 : CertTree := (.conflictDup 2 5 5 7)
theorem t208221_ok : checkTreeNode 11 72 14 [1,8,2,12,5,13,6,0,4,3] [] [] t208221 = true := by
  decide +kernel
def t208220 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208220_ok : checkTreeNode 11 72 14 [1,8,2,12,5,0,6,0,4,3] [13] [] t208220 = true := by
  decide +kernel
def t184990 : CertTree := (.conflictDup 2 5 7 10)
theorem t184990_ok : checkTreeNode 11 72 13 [1,0,2,8,9,6,5,12,4,3] [] [] t184990 = true := by
  decide +kernel
def t184989 : CertTree := (.conflictDup 0 3 4 6)
theorem t184989_ok : checkTreeNode 11 72 13 [1,12,2,8,9,6,5,0,4,3] [] [] t184989 = true := by
  decide +kernel
def t184988 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184988_ok : checkTreeNode 11 72 13 [1,0,2,8,9,6,5,0,4,3] [12] [] t184988 = true := by
  decide +kernel
def t184987 : CertTree := (.advance 5 7 t208242)
theorem t184987_ok : checkTreeNode 11 72 13 [1,9,2,0,6,8,5,0,4,3] [] [] t184987 = true := by
  dsimp only [t184987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208242_ok]
  decide +kernel
def t184986 : CertTree := (.branch false t208239 [(3,t208240),(5,t208241)])
theorem t184986_ok : checkTreeNode 11 72 13 [1,8,2,0,6,0,5,12,4,3] [] [] t184986 = true := by
  dsimp only [t184986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208239_ok,t208240_ok,t208241_ok]
  decide +kernel
def t184985 : CertTree := (.branch false t208236 [(3,t208237),(7,t208238)])
theorem t184985_ok : checkTreeNode 11 72 13 [1,8,2,0,6,12,5,0,4,3] [] [] t184985 = true := by
  dsimp only [t184985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208236_ok,t208237_ok,t208238_ok]
  decide +kernel
def t184984 : CertTree := (.branch false t208233 [(5,t208234),(7,t208235)])
theorem t184984_ok : checkTreeNode 11 72 13 [1,8,2,12,6,0,5,0,4,3] [] [] t184984 = true := by
  dsimp only [t184984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208233_ok,t208234_ok,t208235_ok]
  decide +kernel
def t184983 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t184983_ok : checkTreeNode 11 72 13 [1,8,2,0,6,0,5,0,4,3] [12] [] t184983 = true := by
  decide +kernel
def t184982 : CertTree := (.advance 0 3 t208232)
theorem t184982_ok : checkTreeNode 11 72 13 [1,10,2,6,0,9,5,0,4,3] [] [] t184982 = true := by
  dsimp only [t184982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208232_ok]
  decide +kernel
def t184981 : CertTree := (.advance 0 3 t208231)
theorem t184981_ok : checkTreeNode 11 72 13 [1,10,2,6,9,0,5,0,4,3] [] [] t184981 = true := by
  dsimp only [t184981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208231_ok]
  decide +kernel
def t184980 : CertTree := (.conflictDup 2 5 7 10)
theorem t184980_ok : checkTreeNode 11 72 13 [1,0,2,8,9,5,6,12,4,3] [] [] t184980 = true := by
  decide +kernel
def t184979 : CertTree := (.conflictDup 1 3 4 6)
theorem t184979_ok : checkTreeNode 11 72 13 [1,12,2,8,9,5,6,0,4,3] [] [] t184979 = true := by
  decide +kernel
def t184978 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184978_ok : checkTreeNode 11 72 13 [1,0,2,8,9,5,6,0,4,3] [12] [] t184978 = true := by
  decide +kernel
def t184977 : CertTree := (.advance 0 3 t208230)
theorem t184977_ok : checkTreeNode 11 72 13 [1,10,2,6,0,5,9,0,4,3] [] [] t184977 = true := by
  dsimp only [t184977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208230_ok]
  decide +kernel
def t184976 : CertTree := (.advance 4 6 t208229)
theorem t184976_ok : checkTreeNode 11 72 13 [1,9,2,0,5,8,6,0,4,3] [] [] t184976 = true := by
  dsimp only [t184976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208229_ok]
  decide +kernel
def t184975 : CertTree := (.branch false t208226 [(3,t208227),(5,t208228)])
theorem t184975_ok : checkTreeNode 11 72 13 [1,8,2,0,5,0,6,12,4,3] [] [] t184975 = true := by
  dsimp only [t184975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208226_ok,t208227_ok,t208228_ok]
  decide +kernel
def t184974 : CertTree := (.branch false t208223 [(3,t208224),(7,t208225)])
theorem t184974_ok : checkTreeNode 11 72 13 [1,8,2,0,5,12,6,0,4,3] [] [] t184974 = true := by
  dsimp only [t184974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208223_ok,t208224_ok,t208225_ok]
  decide +kernel
def t184973 : CertTree := (.branch false t208220 [(5,t208221),(7,t208222)])
theorem t184973_ok : checkTreeNode 11 72 13 [1,8,2,12,5,0,6,0,4,3] [] [] t184973 = true := by
  dsimp only [t184973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208220_ok,t208221_ok,t208222_ok]
  decide +kernel
def t184972 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t184972_ok : checkTreeNode 11 72 13 [1,8,2,0,5,0,6,0,4,3] [12] [] t184972 = true := by
  decide +kernel
def t184971 : CertTree := (.conflictDup 4 6 7 10)
theorem t184971_ok : checkTreeNode 11 72 13 [1,0,2,6,5,12,9,10,4,3] [] [] t184971 = true := by
  decide +kernel
def t184970 : CertTree := (.conflictDup 1 3 7 9)
theorem t184970_ok : checkTreeNode 11 72 13 [1,12,2,6,5,0,9,10,4,3] [] [] t184970 = true := by
  decide +kernel
def t184969 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t184969_ok : checkTreeNode 11 72 13 [1,0,2,6,5,0,9,10,4,3] [12] [] t184969 = true := by
  decide +kernel
def t184968 : CertTree := (.conflictDup 5 7 7 10)
theorem t184968_ok : checkTreeNode 11 72 13 [1,0,2,6,5,10,9,12,4,3] [] [] t184968 = true := by
  decide +kernel
def t184967 : CertTree := (.conflictDup 0 3 4 6)
theorem t184967_ok : checkTreeNode 11 72 13 [1,12,2,6,5,10,9,0,4,3] [] [] t184967 = true := by
  decide +kernel
def t184966 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184966_ok : checkTreeNode 11 72 13 [1,0,2,6,5,10,9,0,4,3] [12] [] t184966 = true := by
  decide +kernel
def t184965 : CertTree := (.conflictDup 5 7 7 10)
theorem t184965_ok : checkTreeNode 11 72 13 [1,0,2,6,5,9,10,12,4,3] [] [] t184965 = true := by
  decide +kernel
def t184964 : CertTree := (.conflictDup 1 3 4 6)
theorem t184964_ok : checkTreeNode 11 72 13 [1,12,2,6,5,9,10,0,4,3] [] [] t184964 = true := by
  decide +kernel
def t184963 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184963_ok : checkTreeNode 11 72 13 [1,0,2,6,5,9,10,0,4,3] [12] [] t184963 = true := by
  decide +kernel
def t153015 : CertTree := (.branch false t184988 [(1,t184989),(7,t184990)])
theorem t153015_ok : checkTreeNode 11 72 12 [1,0,2,8,9,6,5,0,4,3] [] [] t153015 = true := by
  dsimp only [t153015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184988_ok,t184989_ok,t184990_ok]
  decide +kernel
def t153014 : CertTree := (.advance 0 3 t184987)
theorem t153014_ok : checkTreeNode 11 72 12 [1,9,2,0,6,8,5,0,4,3] [] [] t153014 = true := by
  dsimp only [t153014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184987_ok]
  decide +kernel
def t153013 : CertTree := (.branch false t184983 [(3,t184984),(5,t184985),(7,t184986)])
theorem t153013_ok : checkTreeNode 11 72 12 [1,8,2,0,6,0,5,0,4,3] [] [] t153013 = true := by
  dsimp only [t153013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184983_ok,t184984_ok,t184985_ok,t184986_ok]
  decide +kernel
def t153012 : CertTree := (.conflictDup 4 6 6 10)
theorem t153012_ok : checkTreeNode 11 72 12 [1,0,2,6,11,10,5,9,4,3] [] [] t153012 = true := by
  decide +kernel
def t153011 : CertTree := (.conflictDup 1 3 7 9)
theorem t153011_ok : checkTreeNode 11 72 12 [1,11,2,6,0,10,5,9,4,3] [] [] t153011 = true := by
  decide +kernel
def t153010 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153010_ok : checkTreeNode 11 72 12 [1,0,2,6,0,10,5,9,4,3] [11] [] t153010 = true := by
  decide +kernel
def t153009 : CertTree := (.conflictDup 2 5 7 10)
theorem t153009_ok : checkTreeNode 11 72 12 [1,0,2,6,10,9,5,11,4,3] [] [] t153009 = true := by
  decide +kernel
def t153008 : CertTree := (.conflictDup 0 3 5 7)
theorem t153008_ok : checkTreeNode 11 72 12 [1,11,2,6,10,9,5,0,4,3] [] [] t153008 = true := by
  decide +kernel
def t153007 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t153007_ok : checkTreeNode 11 72 12 [1,0,2,6,10,9,5,0,4,3] [11] [] t153007 = true := by
  decide +kernel
def t153006 : CertTree := (.advance 1 3 t184982)
theorem t153006_ok : checkTreeNode 11 72 12 [1,10,2,6,0,9,5,0,4,3] [] [] t153006 = true := by
  dsimp only [t153006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184982_ok]
  decide +kernel
def t153005 : CertTree := (.advance 1 3 t184981)
theorem t153005_ok : checkTreeNode 11 72 12 [1,10,2,6,9,0,5,0,4,3] [] [] t153005 = true := by
  dsimp only [t153005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184981_ok]
  decide +kernel
def t153004 : CertTree := (.branch false t184978 [(1,t184979),(7,t184980)])
theorem t153004_ok : checkTreeNode 11 72 12 [1,0,2,8,9,5,6,0,4,3] [] [] t153004 = true := by
  dsimp only [t153004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184978_ok,t184979_ok,t184980_ok]
  decide +kernel
def t153003 : CertTree := (.conflictDup 4 6 7 10)
theorem t153003_ok : checkTreeNode 11 72 12 [1,0,2,6,11,5,10,9,4,3] [] [] t153003 = true := by
  decide +kernel
def t153002 : CertTree := (.conflictDup 1 3 7 9)
theorem t153002_ok : checkTreeNode 11 72 12 [1,11,2,6,0,5,10,9,4,3] [] [] t153002 = true := by
  decide +kernel
def t153001 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153001_ok : checkTreeNode 11 72 12 [1,0,2,6,0,5,10,9,4,3] [11] [] t153001 = true := by
  decide +kernel
def t153000 : CertTree := (.conflictDup 2 5 7 10)
theorem t153000_ok : checkTreeNode 11 72 12 [1,0,2,6,10,5,9,11,4,3] [] [] t153000 = true := by
  decide +kernel
def t152999 : CertTree := (.conflictDup 0 3 5 7)
theorem t152999_ok : checkTreeNode 11 72 12 [1,11,2,6,10,5,9,0,4,3] [] [] t152999 = true := by
  decide +kernel
def t152998 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t152998_ok : checkTreeNode 11 72 12 [1,0,2,6,10,5,9,0,4,3] [11] [] t152998 = true := by
  decide +kernel
def t152997 : CertTree := (.advance 1 3 t184977)
theorem t152997_ok : checkTreeNode 11 72 12 [1,10,2,6,0,5,9,0,4,3] [] [] t152997 = true := by
  dsimp only [t152997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184977_ok]
  decide +kernel
def t152996 : CertTree := (.advance 0 3 t184976)
theorem t152996_ok : checkTreeNode 11 72 12 [1,9,2,0,5,8,6,0,4,3] [] [] t152996 = true := by
  dsimp only [t152996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184976_ok]
  decide +kernel
def t152995 : CertTree := (.branch false t184972 [(3,t184973),(5,t184974),(7,t184975)])
theorem t152995_ok : checkTreeNode 11 72 12 [1,8,2,0,5,0,6,0,4,3] [] [] t152995 = true := by
  dsimp only [t152995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184972_ok,t184973_ok,t184974_ok,t184975_ok]
  decide +kernel
def t152994 : CertTree := (.branch false t184969 [(1,t184970),(5,t184971)])
theorem t152994_ok : checkTreeNode 11 72 12 [1,0,2,6,5,0,9,10,4,3] [] [] t152994 = true := by
  dsimp only [t152994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184969_ok,t184970_ok,t184971_ok]
  decide +kernel
def t152993 : CertTree := (.branch false t184966 [(1,t184967),(7,t184968)])
theorem t152993_ok : checkTreeNode 11 72 12 [1,0,2,6,5,10,9,0,4,3] [] [] t152993 = true := by
  dsimp only [t152993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184966_ok,t184967_ok,t184968_ok]
  decide +kernel
def t152992 : CertTree := (.branch false t184963 [(1,t184964),(7,t184965)])
theorem t152992_ok : checkTreeNode 11 72 12 [1,0,2,6,5,9,10,0,4,3] [] [] t152992 = true := by
  dsimp only [t152992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184963_ok,t184964_ok,t184965_ok]
  decide +kernel
def t114975 : CertTree := (.advance 5 7 t153015)
theorem t114975_ok : checkTreeNode 11 72 11 [1,0,2,8,9,6,5,0,4,3] [] [] t114975 = true := by
  dsimp only [t114975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153015_ok]
  decide +kernel
def t114974 : CertTree := (.conflictDup 2 5 7 10)
theorem t114974_ok : checkTreeNode 11 72 11 [1,0,2,9,6,8,5,10,4,3] [] [] t114974 = true := by
  decide +kernel
def t114973 : CertTree := (.conflictDup 0 3 5 7)
theorem t114973_ok : checkTreeNode 11 72 11 [1,10,2,9,6,8,5,0,4,3] [] [] t114973 = true := by
  decide +kernel
def t114972 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t114972_ok : checkTreeNode 11 72 11 [1,0,2,9,6,8,5,0,4,3] [10] [] t114972 = true := by
  decide +kernel
def t114971 : CertTree := (.advance 1 3 t153014)
theorem t114971_ok : checkTreeNode 11 72 11 [1,9,2,0,6,8,5,0,4,3] [] [] t114971 = true := by
  dsimp only [t114971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153014_ok]
  decide +kernel
def t114970 : CertTree := (.advance 0 3 t153013)
theorem t114970_ok : checkTreeNode 11 72 11 [1,8,2,0,6,0,5,0,4,3] [] [] t114970 = true := by
  dsimp only [t114970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153013_ok]
  decide +kernel
def t114969 : CertTree := (.branch false t153010 [(1,t153011),(4,t153012)])
theorem t114969_ok : checkTreeNode 11 72 11 [1,0,2,6,0,10,5,9,4,3] [] [] t114969 = true := by
  dsimp only [t114969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153010_ok,t153011_ok,t153012_ok]
  decide +kernel
def t114968 : CertTree := (.conflictDup 3 5 7 10)
theorem t114968_ok : checkTreeNode 11 72 11 [1,0,2,6,10,0,5,9,4,3] [] [] t114968 = true := by
  decide +kernel
def t114967 : CertTree := (.conflictDup 0 3 7 9)
theorem t114967_ok : checkTreeNode 11 72 11 [1,10,2,6,0,0,5,9,4,3] [] [] t114967 = true := by
  decide +kernel
def t114966 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t114966_ok : checkTreeNode 11 72 11 [1,0,2,6,0,0,5,9,4,3] [10] [] t114966 = true := by
  decide +kernel
def t114965 : CertTree := (.conflictDup 5 7 7 9)
theorem t114965_ok : checkTreeNode 11 72 11 [1,0,2,6,0,9,5,10,4,3] [] [] t114965 = true := by
  decide +kernel
def t114964 : CertTree := (.branch false t153007 [(1,t153008),(7,t153009)])
theorem t114964_ok : checkTreeNode 11 72 11 [1,0,2,6,10,9,5,0,4,3] [] [] t114964 = true := by
  dsimp only [t114964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153007_ok,t153008_ok,t153009_ok]
  decide +kernel
def t114963 : CertTree := (.advance 0 2 t153006)
theorem t114963_ok : checkTreeNode 11 72 11 [1,10,2,6,0,9,5,0,4,3] [] [] t114963 = true := by
  dsimp only [t114963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153006_ok]
  decide +kernel
def t114962 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114962_ok : checkTreeNode 11 72 11 [1,0,2,6,0,9,5,0,4,3] [10] [] t114962 = true := by
  decide +kernel
def t114961 : CertTree := (.conflictDup 2 5 7 10)
theorem t114961_ok : checkTreeNode 11 72 11 [1,0,2,6,9,0,5,10,4,3] [] [] t114961 = true := by
  decide +kernel
def t114960 : CertTree := (.conflictDup 3 5 5 7)
theorem t114960_ok : checkTreeNode 11 72 11 [1,0,2,6,9,10,5,0,4,3] [] [] t114960 = true := by
  decide +kernel
def t114959 : CertTree := (.advance 0 2 t153005)
theorem t114959_ok : checkTreeNode 11 72 11 [1,10,2,6,9,0,5,0,4,3] [] [] t114959 = true := by
  dsimp only [t114959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153005_ok]
  decide +kernel
def t114958 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114958_ok : checkTreeNode 11 72 11 [1,0,2,6,9,0,5,0,4,3] [10] [] t114958 = true := by
  decide +kernel
def t114957 : CertTree := (.advance 5 7 t153004)
theorem t114957_ok : checkTreeNode 11 72 11 [1,0,2,8,9,5,6,0,4,3] [] [] t114957 = true := by
  dsimp only [t114957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153004_ok]
  decide +kernel
def t114956 : CertTree := (.conflictDup 2 4 7 9)
theorem t114956_ok : checkTreeNode 11 72 11 [1,0,2,10,6,5,9,8,4,3] [] [] t114956 = true := by
  decide +kernel
def t114955 : CertTree := (.conflictDup 1 3 7 9)
theorem t114955_ok : checkTreeNode 11 72 11 [1,10,2,0,6,5,9,8,4,3] [] [] t114955 = true := by
  decide +kernel
def t114954 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t114954_ok : checkTreeNode 11 72 11 [1,0,2,0,6,5,9,8,4,3] [10] [] t114954 = true := by
  decide +kernel
def t114953 : CertTree := (.branch false t153001 [(1,t153002),(4,t153003)])
theorem t114953_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,10,9,4,3] [] [] t114953 = true := by
  dsimp only [t114953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153001_ok,t153002_ok,t153003_ok]
  decide +kernel
def t114952 : CertTree := (.conflictDup 3 5 7 10)
theorem t114952_ok : checkTreeNode 11 72 11 [1,0,2,6,10,5,0,9,4,3] [] [] t114952 = true := by
  decide +kernel
def t114951 : CertTree := (.conflictDup 0 3 7 9)
theorem t114951_ok : checkTreeNode 11 72 11 [1,10,2,6,0,5,0,9,4,3] [] [] t114951 = true := by
  decide +kernel
def t114950 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114950_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,0,9,4,3] [10] [] t114950 = true := by
  decide +kernel
def t114949 : CertTree := (.conflictDup 5 7 7 9)
theorem t114949_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,9,10,4,3] [] [] t114949 = true := by
  decide +kernel
def t114948 : CertTree := (.branch false t152998 [(1,t152999),(7,t153000)])
theorem t114948_ok : checkTreeNode 11 72 11 [1,0,2,6,10,5,9,0,4,3] [] [] t114948 = true := by
  dsimp only [t114948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152998_ok,t152999_ok,t153000_ok]
  decide +kernel
def t114947 : CertTree := (.advance 0 2 t152997)
theorem t114947_ok : checkTreeNode 11 72 11 [1,10,2,6,0,5,9,0,4,3] [] [] t114947 = true := by
  dsimp only [t114947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152997_ok]
  decide +kernel
def t114946 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114946_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,9,0,4,3] [10] [] t114946 = true := by
  decide +kernel
def t114945 : CertTree := (.conflictDup 2 5 7 10)
theorem t114945_ok : checkTreeNode 11 72 11 [1,0,2,6,9,5,0,10,4,3] [] [] t114945 = true := by
  decide +kernel
def t114944 : CertTree := (.conflictDup 3 5 5 7)
theorem t114944_ok : checkTreeNode 11 72 11 [1,0,2,6,9,5,10,0,4,3] [] [] t114944 = true := by
  decide +kernel
def t114943 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t114943_ok : checkTreeNode 11 72 11 [1,10,2,6,9,5,0,0,4,3] [] [] t114943 = true := by
  decide +kernel
def t114942 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t114942_ok : checkTreeNode 11 72 11 [1,0,2,6,9,5,0,0,4,3] [10] [] t114942 = true := by
  decide +kernel
def t114941 : CertTree := (.advance 1 3 t152996)
theorem t114941_ok : checkTreeNode 11 72 11 [1,9,2,0,5,8,6,0,4,3] [] [] t114941 = true := by
  dsimp only [t114941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152996_ok]
  decide +kernel
def t114940 : CertTree := (.advance 0 3 t152995)
theorem t114940_ok : checkTreeNode 11 72 11 [1,8,2,0,5,0,6,0,4,3] [] [] t114940 = true := by
  dsimp only [t114940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152995_ok]
  decide +kernel
def t114939 : CertTree := (.conflictDup 3 6 6 9)
theorem t114939_ok : checkTreeNode 11 72 11 [1,0,2,10,5,6,8,9,4,3] [] [] t114939 = true := by
  decide +kernel
def t114938 : CertTree := (.conflictDup 0 3 7 9)
theorem t114938_ok : checkTreeNode 11 72 11 [1,10,2,0,5,6,8,9,4,3] [] [] t114938 = true := by
  decide +kernel
def t114937 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t114937_ok : checkTreeNode 11 72 11 [1,0,2,0,5,6,8,9,4,3] [10] [] t114937 = true := by
  decide +kernel
def t114936 : CertTree := (.advance 3 5 t152994)
theorem t114936_ok : checkTreeNode 11 72 11 [1,0,2,6,5,0,9,10,4,3] [] [] t114936 = true := by
  dsimp only [t114936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152994_ok]
  decide +kernel
def t114935 : CertTree := (.advance 3 5 t152993)
theorem t114935_ok : checkTreeNode 11 72 11 [1,0,2,6,5,10,9,0,4,3] [] [] t114935 = true := by
  dsimp only [t114935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152993_ok]
  decide +kernel
def t114934 : CertTree := (.conflictDup 0 2 3 5)
theorem t114934_ok : checkTreeNode 11 72 11 [1,10,2,6,5,0,9,0,4,3] [] [] t114934 = true := by
  decide +kernel
def t114933 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114933_ok : checkTreeNode 11 72 11 [1,0,2,6,5,0,9,0,4,3] [10] [] t114933 = true := by
  decide +kernel
def t114932 : CertTree := (.conflictDup 4 6 7 9)
theorem t114932_ok : checkTreeNode 11 72 11 [1,0,2,6,5,9,0,10,4,3] [] [] t114932 = true := by
  decide +kernel
def t114931 : CertTree := (.advance 3 5 t152992)
theorem t114931_ok : checkTreeNode 11 72 11 [1,0,2,6,5,9,10,0,4,3] [] [] t114931 = true := by
  dsimp only [t114931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152992_ok]
  decide +kernel
def t114930 : CertTree := (.conflictDup 0 2 3 5)
theorem t114930_ok : checkTreeNode 11 72 11 [1,10,2,6,5,9,0,0,4,3] [] [] t114930 = true := by
  decide +kernel
def t114929 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t114929_ok : checkTreeNode 11 72 11 [1,0,2,6,5,9,0,0,4,3] [10] [] t114929 = true := by
  decide +kernel
def t76300 : CertTree := (.conflictDup 4 6 6 8)
theorem t76300_ok : checkTreeNode 11 72 10 [1,0,2,0,8,6,5,9,4,3] [] [] t76300 = true := by
  decide +kernel
def t76299 : CertTree := (.conflictDup 2 4 5 7)
theorem t76299_ok : checkTreeNode 11 72 10 [1,0,2,9,8,6,5,0,4,3] [] [] t76299 = true := by
  decide +kernel
def t76298 : CertTree := (.conflictDup 1 3 5 7)
theorem t76298_ok : checkTreeNode 11 72 10 [1,9,2,0,8,6,5,0,4,3] [] [] t76298 = true := by
  decide +kernel
def t76297 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t76297_ok : checkTreeNode 11 72 10 [1,0,2,0,8,6,5,0,4,3] [9] [] t76297 = true := by
  decide +kernel
def t76296 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t76296_ok : checkTreeNode 11 72 10 [1,0,2,8,0,6,5,9,4,3] [] [] t76296 = true := by
  decide +kernel
def t76295 : CertTree := (.advance 2 4 t114975)
theorem t76295_ok : checkTreeNode 11 72 10 [1,0,2,8,9,6,5,0,4,3] [] [] t76295 = true := by
  dsimp only [t76295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114975_ok]
  decide +kernel
def t76294 : CertTree := (.conflictDup 1 3 5 7)
theorem t76294_ok : checkTreeNode 11 72 10 [1,9,2,8,0,6,5,0,4,3] [] [] t76294 = true := by
  decide +kernel
def t76293 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76293_ok : checkTreeNode 11 72 10 [1,0,2,8,0,6,5,0,4,3] [9] [] t76293 = true := by
  decide +kernel
def t76292 : CertTree := (.conflictDup 4 6 7 10)
theorem t76292_ok : checkTreeNode 11 72 10 [1,0,2,0,6,9,5,8,4,3] [] [] t76292 = true := by
  decide +kernel
def t76291 : CertTree := (.conflictDup 3 5 7 10)
theorem t76291_ok : checkTreeNode 11 72 10 [1,0,2,9,6,0,5,8,4,3] [] [] t76291 = true := by
  decide +kernel
def t76290 : CertTree := (.conflictDup 0 3 7 9)
theorem t76290_ok : checkTreeNode 11 72 10 [1,9,2,0,6,0,5,8,4,3] [] [] t76290 = true := by
  decide +kernel
def t76289 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76289_ok : checkTreeNode 11 72 10 [1,0,2,0,6,0,5,8,4,3] [9] [] t76289 = true := by
  decide +kernel
def t76288 : CertTree := (.conflictDup 5 7 7 9)
theorem t76288_ok : checkTreeNode 11 72 10 [1,0,2,0,6,8,5,9,4,3] [] [] t76288 = true := by
  decide +kernel
def t76287 : CertTree := (.branch false t114972 [(1,t114973),(7,t114974)])
theorem t76287_ok : checkTreeNode 11 72 10 [1,0,2,9,6,8,5,0,4,3] [] [] t76287 = true := by
  dsimp only [t76287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114972_ok,t114973_ok,t114974_ok]
  decide +kernel
def t76286 : CertTree := (.advance 0 2 t114971)
theorem t76286_ok : checkTreeNode 11 72 10 [1,9,2,0,6,8,5,0,4,3] [] [] t76286 = true := by
  dsimp only [t76286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114971_ok]
  decide +kernel
def t76285 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t76285_ok : checkTreeNode 11 72 10 [1,0,2,0,6,8,5,0,4,3] [9] [] t76285 = true := by
  decide +kernel
def t76284 : CertTree := (.conflictDup 2 5 7 10)
theorem t76284_ok : checkTreeNode 11 72 10 [1,0,2,8,6,0,5,9,4,3] [] [] t76284 = true := by
  decide +kernel
def t76283 : CertTree := (.conflictDup 3 5 5 7)
theorem t76283_ok : checkTreeNode 11 72 10 [1,0,2,8,6,9,5,0,4,3] [] [] t76283 = true := by
  decide +kernel
def t76282 : CertTree := (.conflictDup 0 2 2 4)
theorem t76282_ok : checkTreeNode 11 72 10 [1,9,2,8,6,0,5,0,4,3] [] [] t76282 = true := by
  decide +kernel
def t76281 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76281_ok : checkTreeNode 11 72 10 [1,0,2,8,6,0,5,0,4,3] [9] [] t76281 = true := by
  decide +kernel
def t76280 : CertTree := (.advance 1 3 t114970)
theorem t76280_ok : checkTreeNode 11 72 10 [1,8,2,0,6,0,5,0,4,3] [] [] t76280 = true := by
  dsimp only [t76280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114970_ok]
  decide +kernel
def t76279 : CertTree := (.branch false t114966 [(1,t114967),(4,t114968),(5,t114969)])
theorem t76279_ok : checkTreeNode 11 72 10 [1,0,2,6,0,0,5,9,4,3] [] [] t76279 = true := by
  dsimp only [t76279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114966_ok,t114967_ok,t114968_ok,t114969_ok]
  decide +kernel
def t76278 : CertTree := (.branch false t114962 [(1,t114963),(4,t114964),(7,t114965)])
theorem t76278_ok : checkTreeNode 11 72 10 [1,0,2,6,0,9,5,0,4,3] [] [] t76278 = true := by
  dsimp only [t76278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114962_ok,t114963_ok,t114964_ok,t114965_ok]
  decide +kernel
def t76277 : CertTree := (.branch false t114958 [(1,t114959),(5,t114960),(7,t114961)])
theorem t76277_ok : checkTreeNode 11 72 10 [1,0,2,6,9,0,5,0,4,3] [] [] t76277 = true := by
  dsimp only [t76277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114958_ok,t114959_ok,t114960_ok,t114961_ok]
  decide +kernel
def t76276 : CertTree := (.dual 5 [(1,p 0x990838f2c52902946),(1,p 0x44841c7962948),(1,p 0x318c)] [])
theorem t76276_ok : checkTreeNode 11 72 10 [1,9,2,6,0,0,5,0,4,3] [] [] t76276 = true := by
  decide +kernel
def t76275 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t76275_ok : checkTreeNode 11 72 10 [1,0,2,6,0,0,5,0,4,3] [9] [] t76275 = true := by
  decide +kernel
def t76274 : CertTree := (.conflictDup 4 6 7 9)
theorem t76274_ok : checkTreeNode 11 72 10 [1,0,2,0,8,5,6,9,4,3] [] [] t76274 = true := by
  decide +kernel
def t76273 : CertTree := (.conflictDup 2 4 5 7)
theorem t76273_ok : checkTreeNode 11 72 10 [1,0,2,9,8,5,6,0,4,3] [] [] t76273 = true := by
  decide +kernel
def t76272 : CertTree := (.conflictDup 1 3 5 7)
theorem t76272_ok : checkTreeNode 11 72 10 [1,9,2,0,8,5,6,0,4,3] [] [] t76272 = true := by
  decide +kernel
def t76271 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t76271_ok : checkTreeNode 11 72 10 [1,0,2,0,8,5,6,0,4,3] [9] [] t76271 = true := by
  decide +kernel
def t76270 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t76270_ok : checkTreeNode 11 72 10 [1,0,2,8,0,5,6,9,4,3] [] [] t76270 = true := by
  decide +kernel
def t76269 : CertTree := (.advance 2 4 t114957)
theorem t76269_ok : checkTreeNode 11 72 10 [1,0,2,8,9,5,6,0,4,3] [] [] t76269 = true := by
  dsimp only [t76269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114957_ok]
  decide +kernel
def t76268 : CertTree := (.conflictDup 1 3 5 7)
theorem t76268_ok : checkTreeNode 11 72 10 [1,9,2,8,0,5,6,0,4,3] [] [] t76268 = true := by
  decide +kernel
def t76267 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76267_ok : checkTreeNode 11 72 10 [1,0,2,8,0,5,6,0,4,3] [9] [] t76267 = true := by
  decide +kernel
def t76266 : CertTree := (.branch false t114954 [(1,t114955),(3,t114956)])
theorem t76266_ok : checkTreeNode 11 72 10 [1,0,2,0,6,5,9,8,4,3] [] [] t76266 = true := by
  dsimp only [t76266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114954_ok,t114955_ok,t114956_ok]
  decide +kernel
def t76265 : CertTree := (.conflictDup 3 5 7 10)
theorem t76265_ok : checkTreeNode 11 72 10 [1,0,2,9,6,5,0,8,4,3] [] [] t76265 = true := by
  decide +kernel
def t76264 : CertTree := (.conflictDup 0 3 7 9)
theorem t76264_ok : checkTreeNode 11 72 10 [1,9,2,0,6,5,0,8,4,3] [] [] t76264 = true := by
  decide +kernel
def t76263 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t76263_ok : checkTreeNode 11 72 10 [1,0,2,0,6,5,0,8,4,3] [9] [] t76263 = true := by
  decide +kernel
def t76262 : CertTree := (.conflictDup 5 7 7 9)
theorem t76262_ok : checkTreeNode 11 72 10 [1,0,2,0,6,5,8,9,4,3] [] [] t76262 = true := by
  decide +kernel
def t76261 : CertTree := (.conflictDup 2 4 4 6)
theorem t76261_ok : checkTreeNode 11 72 10 [1,0,2,9,6,5,8,0,4,3] [] [] t76261 = true := by
  decide +kernel
def t76260 : CertTree := (.conflictDup 1 3 4 6)
theorem t76260_ok : checkTreeNode 11 72 10 [1,9,2,0,6,5,8,0,4,3] [] [] t76260 = true := by
  decide +kernel
def t76259 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t76259_ok : checkTreeNode 11 72 10 [1,0,2,0,6,5,8,0,4,3] [9] [] t76259 = true := by
  decide +kernel
def t76258 : CertTree := (.conflictDup 2 5 7 10)
theorem t76258_ok : checkTreeNode 11 72 10 [1,0,2,8,6,5,0,9,4,3] [] [] t76258 = true := by
  decide +kernel
def t76257 : CertTree := (.conflictDup 3 5 5 7)
theorem t76257_ok : checkTreeNode 11 72 10 [1,0,2,8,6,5,9,0,4,3] [] [] t76257 = true := by
  decide +kernel
def t76256 : CertTree := (.conflictDup 1 3 4 6)
theorem t76256_ok : checkTreeNode 11 72 10 [1,9,2,8,6,5,0,0,4,3] [] [] t76256 = true := by
  decide +kernel
def t76255 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76255_ok : checkTreeNode 11 72 10 [1,0,2,8,6,5,0,0,4,3] [9] [] t76255 = true := by
  decide +kernel
def t76254 : CertTree := (.branch false t114950 [(1,t114951),(4,t114952),(6,t114953)])
theorem t76254_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,0,9,4,3] [] [] t76254 = true := by
  dsimp only [t76254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114950_ok,t114951_ok,t114952_ok,t114953_ok]
  decide +kernel
def t76253 : CertTree := (.branch false t114946 [(1,t114947),(4,t114948),(7,t114949)])
theorem t76253_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,9,0,4,3] [] [] t76253 = true := by
  dsimp only [t76253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114946_ok,t114947_ok,t114948_ok,t114949_ok]
  decide +kernel
def t76252 : CertTree := (.branch false t114942 [(1,t114943),(6,t114944),(7,t114945)])
theorem t76252_ok : checkTreeNode 11 72 10 [1,0,2,6,9,5,0,0,4,3] [] [] t76252 = true := by
  dsimp only [t76252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114942_ok,t114943_ok,t114944_ok,t114945_ok]
  decide +kernel
def t76251 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t76251_ok : checkTreeNode 11 72 10 [1,9,2,6,0,5,0,0,4,3] [] [] t76251 = true := by
  decide +kernel
def t76250 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t76250_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,0,0,4,3] [9] [] t76250 = true := by
  decide +kernel
def t76249 : CertTree := (.conflictDup 4 6 6 8)
theorem t76249_ok : checkTreeNode 11 72 10 [1,0,2,0,5,9,8,6,4,3] [] [] t76249 = true := by
  decide +kernel
def t76248 : CertTree := (.conflictDup 3 5 6 8)
theorem t76248_ok : checkTreeNode 11 72 10 [1,0,2,9,5,0,8,6,4,3] [] [] t76248 = true := by
  decide +kernel
def t76247 : CertTree := (.conflictDup 0 2 7 9)
theorem t76247_ok : checkTreeNode 11 72 10 [1,9,2,0,5,0,8,6,4,3] [] [] t76247 = true := by
  decide +kernel
def t76246 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76246_ok : checkTreeNode 11 72 10 [1,0,2,0,5,0,8,6,4,3] [9] [] t76246 = true := by
  decide +kernel
def t76245 : CertTree := (.conflictDup 5 7 7 10)
theorem t76245_ok : checkTreeNode 11 72 10 [1,0,2,0,5,9,6,8,4,3] [] [] t76245 = true := by
  decide +kernel
def t76244 : CertTree := (.conflictDup 3 5 6 8)
theorem t76244_ok : checkTreeNode 11 72 10 [1,0,2,9,5,0,6,8,4,3] [] [] t76244 = true := by
  decide +kernel
def t76243 : CertTree := (.conflictDup 0 3 7 9)
theorem t76243_ok : checkTreeNode 11 72 10 [1,9,2,0,5,0,6,8,4,3] [] [] t76243 = true := by
  decide +kernel
def t76242 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76242_ok : checkTreeNode 11 72 10 [1,0,2,0,5,0,6,8,4,3] [9] [] t76242 = true := by
  decide +kernel
def t76241 : CertTree := (.conflictDup 4 6 7 9)
theorem t76241_ok : checkTreeNode 11 72 10 [1,0,2,0,5,8,6,9,4,3] [] [] t76241 = true := by
  decide +kernel
def t76240 : CertTree := (.conflictDup 3 5 5 7)
theorem t76240_ok : checkTreeNode 11 72 10 [1,0,2,9,5,8,6,0,4,3] [] [] t76240 = true := by
  decide +kernel
def t76239 : CertTree := (.advance 0 2 t114941)
theorem t76239_ok : checkTreeNode 11 72 10 [1,9,2,0,5,8,6,0,4,3] [] [] t76239 = true := by
  dsimp only [t76239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114941_ok]
  decide +kernel
def t76238 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t76238_ok : checkTreeNode 11 72 10 [1,0,2,0,5,8,6,0,4,3] [9] [] t76238 = true := by
  decide +kernel
def t76237 : CertTree := (.conflictDup 3 5 7 9)
theorem t76237_ok : checkTreeNode 11 72 10 [1,0,2,8,5,0,6,9,4,3] [] [] t76237 = true := by
  decide +kernel
def t76236 : CertTree := (.conflictDup 2 5 5 7)
theorem t76236_ok : checkTreeNode 11 72 10 [1,0,2,8,5,9,6,0,4,3] [] [] t76236 = true := by
  decide +kernel
def t76235 : CertTree := (.conflictDup 0 2 2 4)
theorem t76235_ok : checkTreeNode 11 72 10 [1,9,2,8,5,0,6,0,4,3] [] [] t76235 = true := by
  decide +kernel
def t76234 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76234_ok : checkTreeNode 11 72 10 [1,0,2,8,5,0,6,0,4,3] [9] [] t76234 = true := by
  decide +kernel
def t76233 : CertTree := (.advance 1 3 t114940)
theorem t76233_ok : checkTreeNode 11 72 10 [1,8,2,0,5,0,6,0,4,3] [] [] t76233 = true := by
  dsimp only [t76233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114940_ok]
  decide +kernel
def t76232 : CertTree := (.conflictDup 5 7 7 10)
theorem t76232_ok : checkTreeNode 11 72 10 [1,0,2,0,5,6,9,8,4,3] [] [] t76232 = true := by
  decide +kernel
def t76231 : CertTree := (.conflictDup 2 4 4 6)
theorem t76231_ok : checkTreeNode 11 72 10 [1,0,2,9,5,6,0,8,4,3] [] [] t76231 = true := by
  decide +kernel
def t76230 : CertTree := (.conflictDup 0 3 7 9)
theorem t76230_ok : checkTreeNode 11 72 10 [1,9,2,0,5,6,0,8,4,3] [] [] t76230 = true := by
  decide +kernel
def t76229 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t76229_ok : checkTreeNode 11 72 10 [1,0,2,0,5,6,0,8,4,3] [9] [] t76229 = true := by
  decide +kernel
def t76228 : CertTree := (.branch false t114937 [(1,t114938),(3,t114939)])
theorem t76228_ok : checkTreeNode 11 72 10 [1,0,2,0,5,6,8,9,4,3] [] [] t76228 = true := by
  dsimp only [t76228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114937_ok,t114938_ok,t114939_ok]
  decide +kernel
def t76227 : CertTree := (.conflictDup 3 5 5 7)
theorem t76227_ok : checkTreeNode 11 72 10 [1,0,2,9,5,6,8,0,4,3] [] [] t76227 = true := by
  decide +kernel
def t76226 : CertTree := (.conflictDup 1 3 4 6)
theorem t76226_ok : checkTreeNode 11 72 10 [1,9,2,0,5,6,8,0,4,3] [] [] t76226 = true := by
  decide +kernel
def t76225 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t76225_ok : checkTreeNode 11 72 10 [1,0,2,0,5,6,8,0,4,3] [9] [] t76225 = true := by
  decide +kernel
def t76224 : CertTree := (.conflictDup 3 5 7 9)
theorem t76224_ok : checkTreeNode 11 72 10 [1,0,2,8,5,6,0,9,4,3] [] [] t76224 = true := by
  decide +kernel
def t76223 : CertTree := (.conflictDup 2 5 5 7)
theorem t76223_ok : checkTreeNode 11 72 10 [1,0,2,8,5,6,9,0,4,3] [] [] t76223 = true := by
  decide +kernel
def t76222 : CertTree := (.conflictDup 1 3 4 6)
theorem t76222_ok : checkTreeNode 11 72 10 [1,9,2,8,5,6,0,0,4,3] [] [] t76222 = true := by
  decide +kernel
def t76221 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76221_ok : checkTreeNode 11 72 10 [1,0,2,8,5,6,0,0,4,3] [9] [] t76221 = true := by
  decide +kernel
def t76220 : CertTree := (.conflictDup 2 5 7 9)
theorem t76220_ok : checkTreeNode 11 72 10 [1,0,2,6,5,0,0,9,4,3] [] [] t76220 = true := by
  decide +kernel
def t76219 : CertTree := (.branch false t114933 [(1,t114934),(5,t114935),(7,t114936)])
theorem t76219_ok : checkTreeNode 11 72 10 [1,0,2,6,5,0,9,0,4,3] [] [] t76219 = true := by
  dsimp only [t76219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114933_ok,t114934_ok,t114935_ok,t114936_ok]
  decide +kernel
def t76218 : CertTree := (.branch false t114929 [(1,t114930),(6,t114931),(7,t114932)])
theorem t76218_ok : checkTreeNode 11 72 10 [1,0,2,6,5,9,0,0,4,3] [] [] t76218 = true := by
  dsimp only [t76218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114929_ok,t114930_ok,t114931_ok,t114932_ok]
  decide +kernel
def t76217 : CertTree := (.conflictDup 1 3 3 5)
theorem t76217_ok : checkTreeNode 11 72 10 [1,9,2,6,5,0,0,0,4,3] [] [] t76217 = true := by
  decide +kernel
def t76216 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t76216_ok : checkTreeNode 11 72 10 [1,0,2,6,5,0,0,0,4,3] [9] [] t76216 = true := by
  decide +kernel
def t43337 : CertTree := (.dual 10 [(1,p 0x3cd1883122082),(1,p 0x3c910830e1882)] [])
theorem t43337_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,5,8,4,3] [] [] t43337 = true := by
  decide +kernel
def t43336 : CertTree := (.branch false t76297 [(1,t76298),(3,t76299),(7,t76300)])
theorem t43336_ok : checkTreeNode 11 72 9 [1,0,2,0,8,6,5,0,4,3] [] [] t43336 = true := by
  dsimp only [t43336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76297_ok,t76298_ok,t76299_ok,t76300_ok]
  decide +kernel
def t43335 : CertTree := (.branch false t76293 [(1,t76294),(4,t76295),(7,t76296)])
theorem t43335_ok : checkTreeNode 11 72 9 [1,0,2,8,0,6,5,0,4,3] [] [] t43335 = true := by
  dsimp only [t43335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76293_ok,t76294_ok,t76295_ok,t76296_ok]
  decide +kernel
def t43334 : CertTree := (.conflictDup 0 3 5 7)
theorem t43334_ok : checkTreeNode 11 72 9 [1,8,2,0,0,6,5,0,4,3] [] [] t43334 = true := by
  decide +kernel
def t43333 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a103c910830e1882)] [])
theorem t43333_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,5,0,4,3] [8] [] t43333 = true := by
  decide +kernel
def t43332 : CertTree := (.branch false t76289 [(1,t76290),(3,t76291),(5,t76292)])
theorem t43332_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,5,8,4,3] [] [] t43332 = true := by
  dsimp only [t43332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76289_ok,t76290_ok,t76291_ok,t76292_ok]
  decide +kernel
def t43331 : CertTree := (.branch false t76285 [(1,t76286),(3,t76287),(7,t76288)])
theorem t43331_ok : checkTreeNode 11 72 9 [1,0,2,0,6,8,5,0,4,3] [] [] t43331 = true := by
  dsimp only [t43331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76285_ok,t76286_ok,t76287_ok,t76288_ok]
  decide +kernel
def t43330 : CertTree := (.branch false t76281 [(1,t76282),(5,t76283),(7,t76284)])
theorem t43330_ok : checkTreeNode 11 72 9 [1,0,2,8,6,0,5,0,4,3] [] [] t43330 = true := by
  dsimp only [t43330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76281_ok,t76282_ok,t76283_ok,t76284_ok]
  decide +kernel
def t43329 : CertTree := (.advance 0 2 t76280)
theorem t43329_ok : checkTreeNode 11 72 9 [1,8,2,0,6,0,5,0,4,3] [] [] t43329 = true := by
  dsimp only [t43329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76280_ok]
  decide +kernel
def t43328 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x942078e628b14830e1882)] [])
theorem t43328_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,5,0,4,3] [8] [] t43328 = true := by
  decide +kernel
def t43327 : CertTree := (.branch false t76275 [(1,t76276),(4,t76277),(5,t76278),(7,t76279)])
theorem t43327_ok : checkTreeNode 11 72 9 [1,0,2,6,0,0,5,0,4,3] [] [] t43327 = true := by
  dsimp only [t43327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76275_ok,t76276_ok,t76277_ok,t76278_ok,t76279_ok]
  decide +kernel
def t43326 : CertTree := (.conflictDup 5 7 7 10)
theorem t43326_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,8,6,4,3] [] [] t43326 = true := by
  decide +kernel
def t43325 : CertTree := (.conflictDup 4 6 7 10)
theorem t43325_ok : checkTreeNode 11 72 9 [1,0,2,0,8,5,0,6,4,3] [] [] t43325 = true := by
  decide +kernel
def t43324 : CertTree := (.conflictDup 2 4 7 9)
theorem t43324_ok : checkTreeNode 11 72 9 [1,0,2,8,0,5,0,6,4,3] [] [] t43324 = true := by
  decide +kernel
def t43323 : CertTree := (.conflictDup 1 3 7 9)
theorem t43323_ok : checkTreeNode 11 72 9 [1,8,2,0,0,5,0,6,4,3] [] [] t43323 = true := by
  decide +kernel
def t43322 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t43322_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,0,6,4,3] [8] [] t43322 = true := by
  decide +kernel
def t43321 : CertTree := (.dual 10 [(1,p 0x3cd1883122082),(1,p 0x3c910830e1882)] [])
theorem t43321_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,6,8,4,3] [] [] t43321 = true := by
  decide +kernel
def t43320 : CertTree := (.branch false t76271 [(1,t76272),(3,t76273),(7,t76274)])
theorem t43320_ok : checkTreeNode 11 72 9 [1,0,2,0,8,5,6,0,4,3] [] [] t43320 = true := by
  dsimp only [t43320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76271_ok,t76272_ok,t76273_ok,t76274_ok]
  decide +kernel
def t43319 : CertTree := (.branch false t76267 [(1,t76268),(4,t76269),(7,t76270)])
theorem t43319_ok : checkTreeNode 11 72 9 [1,0,2,8,0,5,6,0,4,3] [] [] t43319 = true := by
  dsimp only [t43319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76267_ok,t76268_ok,t76269_ok,t76270_ok]
  decide +kernel
def t43318 : CertTree := (.conflictDup 0 3 5 7)
theorem t43318_ok : checkTreeNode 11 72 9 [1,8,2,0,0,5,6,0,4,3] [] [] t43318 = true := by
  decide +kernel
def t43317 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a103c910830e1882)] [])
theorem t43317_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,6,0,4,3] [8] [] t43317 = true := by
  decide +kernel
def t43316 : CertTree := (.branch false t76263 [(1,t76264),(3,t76265),(6,t76266)])
theorem t43316_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,0,8,4,3] [] [] t43316 = true := by
  dsimp only [t43316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76263_ok,t76264_ok,t76265_ok,t76266_ok]
  decide +kernel
def t43315 : CertTree := (.branch false t76259 [(1,t76260),(3,t76261),(7,t76262)])
theorem t43315_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,8,0,4,3] [] [] t43315 = true := by
  dsimp only [t43315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76259_ok,t76260_ok,t76261_ok,t76262_ok]
  decide +kernel
def t43314 : CertTree := (.branch false t76255 [(1,t76256),(6,t76257),(7,t76258)])
theorem t43314_ok : checkTreeNode 11 72 9 [1,0,2,8,6,5,0,0,4,3] [] [] t43314 = true := by
  dsimp only [t43314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76255_ok,t76256_ok,t76257_ok,t76258_ok]
  decide +kernel
def t43313 : CertTree := (.conflictDup 0 3 4 6)
theorem t43313_ok : checkTreeNode 11 72 9 [1,8,2,0,6,5,0,0,4,3] [] [] t43313 = true := by
  decide +kernel
def t43312 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t43312_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,0,0,4,3] [8] [] t43312 = true := by
  decide +kernel
def t43311 : CertTree := (.branch false t76250 [(1,t76251),(4,t76252),(6,t76253),(7,t76254)])
theorem t43311_ok : checkTreeNode 11 72 9 [1,0,2,6,0,5,0,0,4,3] [] [] t43311 = true := by
  dsimp only [t43311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76250_ok,t76251_ok,t76252_ok,t76253_ok,t76254_ok]
  decide +kernel
def t43310 : CertTree := (.branch false t76246 [(1,t76247),(3,t76248),(5,t76249)])
theorem t43310_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,8,6,4,3] [] [] t43310 = true := by
  dsimp only [t43310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76246_ok,t76247_ok,t76248_ok,t76249_ok]
  decide +kernel
def t43309 : CertTree := (.conflictDup 4 6 7 10)
theorem t43309_ok : checkTreeNode 11 72 9 [1,0,2,0,5,8,0,6,4,3] [] [] t43309 = true := by
  decide +kernel
def t43308 : CertTree := (.conflictDup 3 5 7 10)
theorem t43308_ok : checkTreeNode 11 72 9 [1,0,2,8,5,0,0,6,4,3] [] [] t43308 = true := by
  decide +kernel
def t43307 : CertTree := (.conflictDup 1 3 7 9)
theorem t43307_ok : checkTreeNode 11 72 9 [1,8,2,0,5,0,0,6,4,3] [] [] t43307 = true := by
  decide +kernel
def t43306 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t43306_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,0,6,4,3] [8] [] t43306 = true := by
  decide +kernel
def t43305 : CertTree := (.branch false t76242 [(1,t76243),(3,t76244),(5,t76245)])
theorem t43305_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,6,8,4,3] [] [] t43305 = true := by
  dsimp only [t43305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76242_ok,t76243_ok,t76244_ok,t76245_ok]
  decide +kernel
def t43304 : CertTree := (.branch false t76238 [(1,t76239),(3,t76240),(7,t76241)])
theorem t43304_ok : checkTreeNode 11 72 9 [1,0,2,0,5,8,6,0,4,3] [] [] t43304 = true := by
  dsimp only [t43304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76238_ok,t76239_ok,t76240_ok,t76241_ok]
  decide +kernel
def t43303 : CertTree := (.branch false t76234 [(1,t76235),(5,t76236),(7,t76237)])
theorem t43303_ok : checkTreeNode 11 72 9 [1,0,2,8,5,0,6,0,4,3] [] [] t43303 = true := by
  dsimp only [t43303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76234_ok,t76235_ok,t76236_ok,t76237_ok]
  decide +kernel
def t43302 : CertTree := (.advance 0 2 t76233)
theorem t43302_ok : checkTreeNode 11 72 9 [1,8,2,0,5,0,6,0,4,3] [] [] t43302 = true := by
  dsimp only [t43302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76233_ok]
  decide +kernel
def t43301 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x942078e628b14830e1882)] [])
theorem t43301_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,6,0,4,3] [8] [] t43301 = true := by
  decide +kernel
def t43300 : CertTree := (.branch false t76229 [(1,t76230),(3,t76231),(6,t76232)])
theorem t43300_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,0,8,4,3] [] [] t43300 = true := by
  dsimp only [t43300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76229_ok,t76230_ok,t76231_ok,t76232_ok]
  decide +kernel
def t43299 : CertTree := (.branch false t76225 [(1,t76226),(3,t76227),(7,t76228)])
theorem t43299_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,8,0,4,3] [] [] t43299 = true := by
  dsimp only [t43299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76225_ok,t76226_ok,t76227_ok,t76228_ok]
  decide +kernel
def t43298 : CertTree := (.branch false t76221 [(1,t76222),(6,t76223),(7,t76224)])
theorem t43298_ok : checkTreeNode 11 72 9 [1,0,2,8,5,6,0,0,4,3] [] [] t43298 = true := by
  dsimp only [t43298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76221_ok,t76222_ok,t76223_ok,t76224_ok]
  decide +kernel
def t43297 : CertTree := (.conflictDup 0 3 4 6)
theorem t43297_ok : checkTreeNode 11 72 9 [1,8,2,0,5,6,0,0,4,3] [] [] t43297 = true := by
  decide +kernel
def t43296 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t43296_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,0,0,4,3] [8] [] t43296 = true := by
  decide +kernel
def t43295 : CertTree := (.branch false t76216 [(1,t76217),(5,t76218),(6,t76219),(7,t76220)])
theorem t43295_ok : checkTreeNode 11 72 9 [1,0,2,6,5,0,0,0,4,3] [] [] t43295 = true := by
  dsimp only [t43295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76216_ok,t76217_ok,t76218_ok,t76219_ok,t76220_ok]
  decide +kernel
def t21149 : CertTree := (.branch false t43333 [(1,t43334),(3,t43335),(4,t43336),(7,t43337)])
theorem t21149_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,5,0,4,3] [] [] t21149 = true := by
  dsimp only [t21149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43333_ok,t43334_ok,t43335_ok,t43336_ok,t43337_ok]
  decide +kernel
def t21148 : CertTree := (.branch false t43328 [(1,t43329),(3,t43330),(5,t43331),(7,t43332)])
theorem t21148_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,5,0,4,3] [] [] t21148 = true := by
  dsimp only [t21148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43328_ok,t43329_ok,t43330_ok,t43331_ok,t43332_ok]
  decide +kernel
def t21147 : CertTree := (.advance 2 4 t43327)
theorem t21147_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,5,0,4,3] [] [] t21147 = true := by
  dsimp only [t21147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43327_ok]
  decide +kernel
def t21146 : CertTree := (.branch false t43322 [(1,t43323),(3,t43324),(4,t43325),(6,t43326)])
theorem t21146_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,0,6,4,3] [] [] t21146 = true := by
  dsimp only [t21146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43322_ok,t43323_ok,t43324_ok,t43325_ok,t43326_ok]
  decide +kernel
def t21145 : CertTree := (.branch false t43317 [(1,t43318),(3,t43319),(4,t43320),(7,t43321)])
theorem t21145_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,6,0,4,3] [] [] t21145 = true := by
  dsimp only [t21145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43317_ok,t43318_ok,t43319_ok,t43320_ok,t43321_ok]
  decide +kernel
def t21144 : CertTree := (.branch false t43312 [(1,t43313),(3,t43314),(6,t43315),(7,t43316)])
theorem t21144_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,0,0,4,3] [] [] t21144 = true := by
  dsimp only [t21144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43312_ok,t43313_ok,t43314_ok,t43315_ok,t43316_ok]
  decide +kernel
def t21143 : CertTree := (.advance 2 4 t43311)
theorem t21143_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,0,0,4,3] [] [] t21143 = true := by
  dsimp only [t21143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43311_ok]
  decide +kernel
def t21142 : CertTree := (.branch false t43306 [(1,t43307),(3,t43308),(5,t43309),(6,t43310)])
theorem t21142_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,0,6,4,3] [] [] t21142 = true := by
  dsimp only [t21142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43306_ok,t43307_ok,t43308_ok,t43309_ok,t43310_ok]
  decide +kernel
def t21141 : CertTree := (.branch false t43301 [(1,t43302),(3,t43303),(5,t43304),(7,t43305)])
theorem t21141_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,6,0,4,3] [] [] t21141 = true := by
  dsimp only [t21141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43301_ok,t43302_ok,t43303_ok,t43304_ok,t43305_ok]
  decide +kernel
def t21140 : CertTree := (.branch false t43296 [(1,t43297),(3,t43298),(6,t43299),(7,t43300)])
theorem t21140_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,0,0,4,3] [] [] t21140 = true := by
  dsimp only [t21140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43296_ok,t43297_ok,t43298_ok,t43299_ok,t43300_ok]
  decide +kernel
def t21139 : CertTree := (.advance 2 4 t43295)
theorem t21139_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,0,0,4,3] [] [] t21139 = true := by
  dsimp only [t21139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43295_ok]
  decide +kernel
def t7829 : CertTree := (.dual 10001 [(1667,p 0x113cb14830e1882),(833,p 0xf2cb10830e1882)] [])
theorem t7829_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,5,6,4,3] [] [] t7829 = true := by
  decide +kernel
def t7828 : CertTree := (.advance 8 10 t21149)
theorem t7828_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,5,0,4,3] [] [] t7828 = true := by
  dsimp only [t7828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21149_ok]
  decide +kernel
def t7827 : CertTree := (.advance 8 10 t21148)
theorem t7827_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,5,0,4,3] [] [] t7827 = true := by
  dsimp only [t7827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21148_ok]
  decide +kernel
def t7826 : CertTree := (.advance 8 10 t21147)
theorem t7826_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,5,0,4,3] [] [] t7826 = true := by
  dsimp only [t7826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21147_ok]
  decide +kernel
def t7825 : CertTree := (.conflictDup 0 2 8 10)
theorem t7825_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,5,0,4,3] [] [] t7825 = true := by
  decide +kernel
def t7824 : CertTree := (.dual 10001 [(1250,p 0xa9483913cd1483122082),(417,p 0x52103cd14840e1882),(416,p 0x34b10840a1082)] [])
theorem t7824_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,5,0,4,3] [6] [] t7824 = true := by
  decide +kernel
def t7823 : CertTree := (.advance 8 10 t21146)
theorem t7823_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,6,4,3] [] [] t7823 = true := by
  dsimp only [t7823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21146_ok]
  decide +kernel
def t7822 : CertTree := (.advance 8 10 t21145)
theorem t7822_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,6,0,4,3] [] [] t7822 = true := by
  dsimp only [t7822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21145_ok]
  decide +kernel
def t7821 : CertTree := (.advance 8 10 t21144)
theorem t7821_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,0,0,4,3] [] [] t7821 = true := by
  dsimp only [t7821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21144_ok]
  decide +kernel
def t7820 : CertTree := (.advance 8 10 t21143)
theorem t7820_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,0,0,4,3] [] [] t7820 = true := by
  dsimp only [t7820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21143_ok]
  decide +kernel
def t7819 : CertTree := (.conflictDup 0 2 8 10)
theorem t7819_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,0,0,4,3] [] [] t7819 = true := by
  decide +kernel
def t7818 : CertTree := (.dual 10002 [(366,p 0xaaa51cc44f1883162882),(610,p 0xaaa41cc3cd1483122082),(244,p 0xa9e39cc34b10830e1882),(365,p 0x2a78e730d14840e1882),(244,p 0x2278e730d10840e1882)] [])
theorem t7818_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,0,4,3] [6] [] t7818 = true := by
  decide +kernel
def t7817 : CertTree := (.advance 8 10 t21142)
theorem t7817_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,6,4,3] [] [] t7817 = true := by
  dsimp only [t7817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21142_ok]
  decide +kernel
def t7816 : CertTree := (.advance 8 10 t21141)
theorem t7816_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,6,0,4,3] [] [] t7816 = true := by
  dsimp only [t7816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21141_ok]
  decide +kernel
def t7815 : CertTree := (.advance 8 10 t21140)
theorem t7815_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,0,0,4,3] [] [] t7815 = true := by
  dsimp only [t7815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21140_ok]
  decide +kernel
def t7814 : CertTree := (.advance 8 10 t21139)
theorem t7814_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,0,0,4,3] [] [] t7814 = true := by
  dsimp only [t7814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21139_ok]
  decide +kernel
def t7813 : CertTree := (.conflictDup 0 2 8 10)
theorem t7813_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,0,0,4,3] [] [] t7813 = true := by
  decide +kernel
def t7812 : CertTree := (.dual 10000 [(238,p 0xaaaa90628f1883162882),(714,p 0xaaa88e628d1483122082),(238,p 0xa9e78e628b14830e1882),(477,p 0x2a79e318a14840e1882),(238,p 0x2679e318a14840e1882)] [])
theorem t7812_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,0,4,3] [6] [] t7812 = true := by
  decide +kernel
def t2254 : CertTree := (.branch false t7824 [(1,t7825),(3,t7826),(4,t7827),(5,t7828),(7,t7829)])
theorem t2254_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,5,0,4,3] [] [] t2254 = true := by
  dsimp only [t2254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7824_ok,t7825_ok,t7826_ok,t7827_ok,t7828_ok,t7829_ok]
  decide +kernel
def t2253 : CertTree := (.branch false t7818 [(1,t7819),(3,t7820),(4,t7821),(6,t7822),(7,t7823)])
theorem t2253_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,0,0,4,3] [] [] t2253 = true := by
  dsimp only [t2253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7818_ok,t7819_ok,t7820_ok,t7821_ok,t7822_ok,t7823_ok]
  decide +kernel
def t2252 : CertTree := (.branch false t7812 [(1,t7813),(3,t7814),(5,t7815),(6,t7816),(7,t7817)])
theorem t2252_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,0,0,4,3] [] [] t2252 = true := by
  dsimp only [t2252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7812_ok,t7813_ok,t7814_ok,t7815_ok,t7816_ok,t7817_ok]
  decide +kernel
end Pure11L72
