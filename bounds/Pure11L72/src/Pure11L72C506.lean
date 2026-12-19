import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227164 : CertTree := (.conflictDup 2 5 7 10)
theorem t227164_ok : checkTreeNode 11 72 16 [1,11,5,15,4,3,6,14,8,2] [] [] t227164 = true := by
  decide +kernel
def t227163 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t227163_ok : checkTreeNode 11 72 16 [1,11,5,0,4,3,6,14,8,2] [15] [] t227163 = true := by
  decide +kernel
def t227162 : CertTree := (.conflictDup 2 5 7 9)
theorem t227162_ok : checkTreeNode 11 72 16 [1,11,5,14,4,3,6,15,8,2] [] [] t227162 = true := by
  decide +kernel
def t227161 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227161_ok : checkTreeNode 11 72 16 [1,11,5,14,4,3,6,0,8,2] [15] [] t227161 = true := by
  decide +kernel
def t227160 : CertTree := (.conflictDup 1 3 7 9)
theorem t227160_ok : checkTreeNode 11 72 16 [1,5,15,9,4,3,11,12,8,2] [] [] t227160 = true := by
  decide +kernel
def t227159 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227159_ok : checkTreeNode 11 72 16 [1,5,0,9,4,3,11,12,8,2] [15] [] t227159 = true := by
  decide +kernel
def t227158 : CertTree := (.conflictDup 4 7 7 9)
theorem t227158_ok : checkTreeNode 11 72 16 [1,0,8,4,6,3,11,15,5,2] [] [] t227158 = true := by
  decide +kernel
def t227157 : CertTree := (.conflictDup 0 3 3 7)
theorem t227157_ok : checkTreeNode 11 72 16 [1,15,8,4,6,3,11,0,5,2] [] [] t227157 = true := by
  decide +kernel
def t227156 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t227156_ok : checkTreeNode 11 72 16 [1,0,8,4,6,3,11,0,5,2] [15] [] t227156 = true := by
  decide +kernel
def t223253 : CertTree := (.branch false t227163 [(3,t227164)])
theorem t223253_ok : checkTreeNode 11 72 15 [1,11,5,0,4,3,6,14,8,2] [] [] t223253 = true := by
  dsimp only [t223253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227163_ok,t227164_ok]
  decide +kernel
def t223252 : CertTree := (.branch false t227161 [(7,t227162)])
theorem t223252_ok : checkTreeNode 11 72 15 [1,11,5,14,4,3,6,0,8,2] [] [] t223252 = true := by
  dsimp only [t223252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227161_ok,t227162_ok]
  decide +kernel
def t223251 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t223251_ok : checkTreeNode 11 72 15 [1,11,5,0,4,3,6,0,8,2] [14] [] t223251 = true := by
  decide +kernel
def t223250 : CertTree := (.conflictDup 2 6 6 10)
theorem t223250_ok : checkTreeNode 11 72 15 [1,5,14,11,4,3,9,13,8,2] [] [] t223250 = true := by
  decide +kernel
def t223249 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223249_ok : checkTreeNode 11 72 15 [1,5,0,11,4,3,9,13,8,2] [14] [] t223249 = true := by
  decide +kernel
def t223248 : CertTree := (.branch false t227159 [(2,t227160)])
theorem t223248_ok : checkTreeNode 11 72 15 [1,5,0,9,4,3,11,12,8,2] [] [] t223248 = true := by
  dsimp only [t223248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227159_ok,t227160_ok]
  decide +kernel
def t223247 : CertTree := (.conflictDup 1 3 7 9)
theorem t223247_ok : checkTreeNode 11 72 15 [1,5,14,8,4,3,13,10,9,2] [] [] t223247 = true := by
  decide +kernel
def t223246 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223246_ok : checkTreeNode 11 72 15 [1,5,0,8,4,3,13,10,9,2] [14] [] t223246 = true := by
  decide +kernel
def t223245 : CertTree := (.conflictDup 1 3 5 7)
theorem t223245_ok : checkTreeNode 11 72 15 [1,9,8,4,0,3,14,6,5,2] [] [] t223245 = true := by
  decide +kernel
def t223244 : CertTree := (.conflictDup 1 3 4 6)
theorem t223244_ok : checkTreeNode 11 72 15 [1,9,8,4,14,3,0,6,5,2] [] [] t223244 = true := by
  decide +kernel
def t223243 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t223243_ok : checkTreeNode 11 72 15 [1,9,8,4,0,3,0,6,5,2] [14] [] t223243 = true := by
  decide +kernel
def t223242 : CertTree := (.branch false t227156 [(1,t227157),(7,t227158)])
theorem t223242_ok : checkTreeNode 11 72 15 [1,0,8,4,6,3,11,0,5,2] [] [] t223242 = true := by
  dsimp only [t223242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227156_ok,t227157_ok,t227158_ok]
  decide +kernel
def t223241 : CertTree := (.conflictDup 2 5 7 9)
theorem t223241_ok : checkTreeNode 11 72 15 [1,0,6,4,9,3,8,14,5,2] [] [] t223241 = true := by
  decide +kernel
def t223240 : CertTree := (.conflictDup 1 3 4 7)
theorem t223240_ok : checkTreeNode 11 72 15 [1,14,6,4,9,3,8,0,5,2] [] [] t223240 = true := by
  decide +kernel
def t223239 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t223239_ok : checkTreeNode 11 72 15 [1,0,6,4,9,3,8,0,5,2] [14] [] t223239 = true := by
  decide +kernel
def t214005 : CertTree := (.branch false t223251 [(3,t223252),(7,t223253)])
theorem t214005_ok : checkTreeNode 11 72 14 [1,11,5,0,4,3,6,0,8,2] [] [] t214005 = true := by
  dsimp only [t214005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223251_ok,t223252_ok,t223253_ok]
  decide +kernel
def t214004 : CertTree := (.conflictDup 3 6 6 8)
theorem t214004_ok : checkTreeNode 11 72 14 [1,5,0,13,4,3,9,11,8,2] [] [] t214004 = true := by
  decide +kernel
def t214003 : CertTree := (.conflictDup 0 3 7 9)
theorem t214003_ok : checkTreeNode 11 72 14 [1,5,13,0,4,3,9,11,8,2] [] [] t214003 = true := by
  decide +kernel
def t214002 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t214002_ok : checkTreeNode 11 72 14 [1,5,0,0,4,3,9,11,8,2] [13] [] t214002 = true := by
  decide +kernel
def t214001 : CertTree := (.branch false t223249 [(2,t223250)])
theorem t214001_ok : checkTreeNode 11 72 14 [1,5,0,11,4,3,9,13,8,2] [] [] t214001 = true := by
  dsimp only [t214001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223249_ok,t223250_ok]
  decide +kernel
def t214000 : CertTree := (.conflictDup 1 3 3 6)
theorem t214000_ok : checkTreeNode 11 72 14 [1,5,13,11,4,3,9,0,8,2] [] [] t214000 = true := by
  decide +kernel
def t213999 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t213999_ok : checkTreeNode 11 72 14 [1,5,0,11,4,3,9,0,8,2] [13] [] t213999 = true := by
  decide +kernel
def t213998 : CertTree := (.advance 5 7 t223248)
theorem t213998_ok : checkTreeNode 11 72 14 [1,5,0,9,4,3,11,12,8,2] [] [] t213998 = true := by
  dsimp only [t213998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223248_ok]
  decide +kernel
def t213997 : CertTree := (.conflictDup 0 3 5 7)
theorem t213997_ok : checkTreeNode 11 72 14 [1,5,10,0,4,3,13,8,9,2] [12] [] t213997 = true := by
  decide +kernel
def t213996 : CertTree := (.conflictDup 3 5 7 9)
theorem t213996_ok : checkTreeNode 11 72 14 [1,5,10,13,4,3,0,8,9,2] [12] [] t213996 = true := by
  decide +kernel
def t213995 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t213995_ok : checkTreeNode 11 72 14 [1,5,10,0,4,3,0,8,9,2] [13,12] [] t213995 = true := by
  decide +kernel
def t213994 : CertTree := (.conflictDup 3 5 6 8)
theorem t213994_ok : checkTreeNode 11 72 14 [1,5,0,13,4,3,8,9,10,2] [] [] t213994 = true := by
  decide +kernel
def t213993 : CertTree := (.conflictDup 0 3 7 9)
theorem t213993_ok : checkTreeNode 11 72 14 [1,5,13,0,4,3,8,9,10,2] [] [] t213993 = true := by
  decide +kernel
def t213992 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t213992_ok : checkTreeNode 11 72 14 [1,5,0,0,4,3,8,9,10,2] [13] [] t213992 = true := by
  decide +kernel
def t213991 : CertTree := (.branch false t223246 [(2,t223247)])
theorem t213991_ok : checkTreeNode 11 72 14 [1,5,0,8,4,3,13,10,9,2] [] [] t213991 = true := by
  dsimp only [t213991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223246_ok,t223247_ok]
  decide +kernel
def t213990 : CertTree := (.conflictDup 2 4 7 10)
theorem t213990_ok : checkTreeNode 11 72 14 [1,5,13,8,4,3,0,10,9,2] [] [] t213990 = true := by
  decide +kernel
def t213989 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t213989_ok : checkTreeNode 11 72 14 [1,5,0,8,4,3,0,10,9,2] [13] [] t213989 = true := by
  decide +kernel
def t213988 : CertTree := (.branch false t223243 [(4,t223244),(6,t223245)])
theorem t213988_ok : checkTreeNode 11 72 14 [1,9,8,4,0,3,0,6,5,2] [] [] t213988 = true := by
  dsimp only [t213988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223243_ok,t223244_ok,t223245_ok]
  decide +kernel
def t213987 : CertTree := (.conflictDup 2 5 5 8)
theorem t213987_ok : checkTreeNode 11 72 14 [1,0,10,4,8,3,6,13,5,2] [] [] t213987 = true := by
  decide +kernel
def t213986 : CertTree := (.conflictDup 0 2 2 4)
theorem t213986_ok : checkTreeNode 11 72 14 [1,13,10,4,8,3,6,0,5,2] [] [] t213986 = true := by
  decide +kernel
def t213985 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213985_ok : checkTreeNode 11 72 14 [1,0,10,4,8,3,6,0,5,2] [13] [] t213985 = true := by
  decide +kernel
def t213984 : CertTree := (.conflictDup 1 3 7 9)
theorem t213984_ok : checkTreeNode 11 72 14 [1,10,8,4,0,3,6,13,5,2] [] [] t213984 = true := by
  decide +kernel
def t213983 : CertTree := (.conflictDup 1 4 4 7)
theorem t213983_ok : checkTreeNode 11 72 14 [1,10,8,4,13,3,6,0,5,2] [] [] t213983 = true := by
  decide +kernel
def t213982 : CertTree := (.dual 10001 [(159,p 0x15290714830f1ca40e51872883942),(952,p 0x54a41c520c3c72903146)] [])
theorem t213982_ok : checkTreeNode 11 72 14 [1,10,8,4,0,3,6,0,5,2] [13] [] t213982 = true := by
  decide +kernel
def t213981 : CertTree := (.advance 5 7 t223242)
theorem t213981_ok : checkTreeNode 11 72 14 [1,0,8,4,6,3,11,0,5,2] [] [] t213981 = true := by
  dsimp only [t213981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223242_ok]
  decide +kernel
def t213980 : CertTree := (.branch false t223239 [(1,t223240),(7,t223241)])
theorem t213980_ok : checkTreeNode 11 72 14 [1,0,6,4,9,3,8,0,5,2] [] [] t213980 = true := by
  dsimp only [t213980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223239_ok,t223240_ok,t223241_ok]
  decide +kernel
def t213979 : CertTree := (.conflictDup 5 7 7 10)
theorem t213979_ok : checkTreeNode 11 72 14 [1,0,6,4,8,3,13,9,5,2] [] [] t213979 = true := by
  decide +kernel
def t213978 : CertTree := (.conflictDup 0 2 7 9)
theorem t213978_ok : checkTreeNode 11 72 14 [1,13,6,4,8,3,0,9,5,2] [] [] t213978 = true := by
  decide +kernel
def t213977 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t213977_ok : checkTreeNode 11 72 14 [1,0,6,4,8,3,0,9,5,2] [13] [] t213977 = true := by
  decide +kernel
def t195483 : CertTree := (.conflictDup 4 7 7 10)
theorem t195483_ok : checkTreeNode 11 72 13 [1,9,5,0,4,3,12,11,6,2] [] [] t195483 = true := by
  decide +kernel
def t195482 : CertTree := (.conflictDup 3 6 7 10)
theorem t195482_ok : checkTreeNode 11 72 13 [1,9,5,12,4,3,0,11,6,2] [] [] t195482 = true := by
  decide +kernel
def t195481 : CertTree := (.dual 3 [(1,p 0x1e39cc1ce5162106)] [])
theorem t195481_ok : checkTreeNode 11 72 13 [1,9,5,0,4,3,0,11,6,2] [12] [] t195481 = true := by
  decide +kernel
def t195480 : CertTree := (.conflictDup 2 5 7 10)
theorem t195480_ok : checkTreeNode 11 72 13 [1,0,5,12,4,3,6,11,8,2] [] [] t195480 = true := by
  decide +kernel
def t195479 : CertTree := (.conflictDup 1 3 6 8)
theorem t195479_ok : checkTreeNode 11 72 13 [1,12,5,0,4,3,6,11,8,2] [] [] t195479 = true := by
  decide +kernel
def t195478 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t195478_ok : checkTreeNode 11 72 13 [1,0,5,0,4,3,6,11,8,2] [12] [] t195478 = true := by
  decide +kernel
def t195477 : CertTree := (.advance 4 7 t214005)
theorem t195477_ok : checkTreeNode 11 72 13 [1,11,5,0,4,3,6,0,8,2] [] [] t195477 = true := by
  dsimp only [t195477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214005_ok]
  decide +kernel
def t195476 : CertTree := (.conflictDup 3 6 7 10)
theorem t195476_ok : checkTreeNode 11 72 13 [1,5,0,12,4,3,11,9,8,2] [] [] t195476 = true := by
  decide +kernel
def t195475 : CertTree := (.conflictDup 1 3 7 9)
theorem t195475_ok : checkTreeNode 11 72 13 [1,5,12,0,4,3,11,9,8,2] [] [] t195475 = true := by
  decide +kernel
def t195474 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t195474_ok : checkTreeNode 11 72 13 [1,5,0,0,4,3,11,9,8,2] [12] [] t195474 = true := by
  decide +kernel
def t195473 : CertTree := (.conflictDup 4 7 7 10)
theorem t195473_ok : checkTreeNode 11 72 13 [1,5,0,11,4,3,12,9,8,2] [] [] t195473 = true := by
  decide +kernel
def t195472 : CertTree := (.conflictDup 1 3 7 9)
theorem t195472_ok : checkTreeNode 11 72 13 [1,5,12,11,4,3,0,9,8,2] [] [] t195472 = true := by
  decide +kernel
def t195471 : CertTree := (.dual 3 [(1,p 0x3c739839ca1c318818c2)] [])
theorem t195471_ok : checkTreeNode 11 72 13 [1,5,0,11,4,3,0,9,8,2] [12] [] t195471 = true := by
  decide +kernel
def t195470 : CertTree := (.branch false t214002 [(2,t214003),(3,t214004)])
theorem t195470_ok : checkTreeNode 11 72 13 [1,5,0,0,4,3,9,11,8,2] [] [] t195470 = true := by
  dsimp only [t195470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214002_ok,t214003_ok,t214004_ok]
  decide +kernel
def t195469 : CertTree := (.branch false t213999 [(2,t214000),(7,t214001)])
theorem t195469_ok : checkTreeNode 11 72 13 [1,5,0,11,4,3,9,0,8,2] [] [] t195469 = true := by
  dsimp only [t195469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213999_ok,t214000_ok,t214001_ok]
  decide +kernel
def t195468 : CertTree := (.conflictDup 4 7 7 9)
theorem t195468_ok : checkTreeNode 11 72 13 [1,5,0,9,4,3,12,11,8,2] [] [] t195468 = true := by
  decide +kernel
def t195467 : CertTree := (.conflictDup 2 4 7 10)
theorem t195467_ok : checkTreeNode 11 72 13 [1,5,12,9,4,3,0,11,8,2] [] [] t195467 = true := by
  decide +kernel
def t195466 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t195466_ok : checkTreeNode 11 72 13 [1,5,0,9,4,3,0,11,8,2] [12] [] t195466 = true := by
  decide +kernel
def t195465 : CertTree := (.advance 3 5 t213998)
theorem t195465_ok : checkTreeNode 11 72 13 [1,5,0,9,4,3,11,12,8,2] [] [] t195465 = true := by
  dsimp only [t195465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213998_ok]
  decide +kernel
def t195464 : CertTree := (.conflictDup 0 3 4 7)
theorem t195464_ok : checkTreeNode 11 72 13 [1,5,12,9,4,3,11,0,8,2] [] [] t195464 = true := by
  decide +kernel
def t195463 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t195463_ok : checkTreeNode 11 72 13 [1,5,0,9,4,3,11,0,8,2] [12] [] t195463 = true := by
  decide +kernel
def t195462 : CertTree := (.conflictDup 4 7 7 9)
theorem t195462_ok : checkTreeNode 11 72 13 [1,5,9,0,4,3,12,11,8,2] [] [] t195462 = true := by
  decide +kernel
def t195461 : CertTree := (.conflictDup 2 4 7 10)
theorem t195461_ok : checkTreeNode 11 72 13 [1,5,9,12,4,3,0,11,8,2] [] [] t195461 = true := by
  decide +kernel
def t195460 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t195460_ok : checkTreeNode 11 72 13 [1,5,9,0,4,3,0,11,8,2] [12] [] t195460 = true := by
  decide +kernel
def t195459 : CertTree := (.conflictDup 4 7 7 10)
theorem t195459_ok : checkTreeNode 11 72 13 [1,5,10,0,4,3,12,8,9,2] [] [] t195459 = true := by
  decide +kernel
def t195458 : CertTree := (.conflictDup 3 6 7 10)
theorem t195458_ok : checkTreeNode 11 72 13 [1,5,10,12,4,3,0,8,9,2] [] [] t195458 = true := by
  decide +kernel
def t195457 : CertTree := (.branch false t213995 [(3,t213996),(6,t213997)])
theorem t195457_ok : checkTreeNode 11 72 13 [1,5,10,0,4,3,0,8,9,2] [12] [] t195457 = true := by
  dsimp only [t195457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213995_ok,t213996_ok,t213997_ok]
  decide +kernel
def t195456 : CertTree := (.branch false t213992 [(2,t213993),(3,t213994)])
theorem t195456_ok : checkTreeNode 11 72 13 [1,5,0,0,4,3,8,9,10,2] [] [] t195456 = true := by
  dsimp only [t195456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213992_ok,t213993_ok,t213994_ok]
  decide +kernel
def t195455 : CertTree := (.conflictDup 3 7 7 10)
theorem t195455_ok : checkTreeNode 11 72 13 [1,5,0,9,4,3,8,10,12,2] [] [] t195455 = true := by
  decide +kernel
def t195454 : CertTree := (.conflictDup 0 3 6 8)
theorem t195454_ok : checkTreeNode 11 72 13 [1,5,12,9,4,3,8,10,0,2] [] [] t195454 = true := by
  decide +kernel
def t195453 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195453_ok : checkTreeNode 11 72 13 [1,5,0,9,4,3,8,10,0,2] [12] [] t195453 = true := by
  decide +kernel
def t195452 : CertTree := (.branch false t213989 [(2,t213990),(6,t213991)])
theorem t195452_ok : checkTreeNode 11 72 13 [1,5,0,8,4,3,0,10,9,2] [] [] t195452 = true := by
  dsimp only [t195452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213989_ok,t213990_ok,t213991_ok]
  decide +kernel
def t195451 : CertTree := (.conflictDup 4 7 7 9)
theorem t195451_ok : checkTreeNode 11 72 13 [1,5,8,0,4,3,12,10,9,2] [] [] t195451 = true := by
  decide +kernel
def t195450 : CertTree := (.conflictDup 3 6 7 9)
theorem t195450_ok : checkTreeNode 11 72 13 [1,5,8,12,4,3,0,10,9,2] [] [] t195450 = true := by
  decide +kernel
def t195449 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t195449_ok : checkTreeNode 11 72 13 [1,5,8,0,4,3,0,10,9,2] [12] [] t195449 = true := by
  decide +kernel
def t195448 : CertTree := (.advance 7 10 t213988)
theorem t195448_ok : checkTreeNode 11 72 13 [1,9,8,4,0,3,0,6,5,2] [] [] t195448 = true := by
  dsimp only [t195448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213988_ok]
  decide +kernel
def t195447 : CertTree := (.conflictDup 0 4 6 9)
theorem t195447_ok : checkTreeNode 11 72 13 [1,8,10,4,0,3,12,6,5,2] [] [] t195447 = true := by
  decide +kernel
def t195446 : CertTree := (.conflictDup 0 3 3 6)
theorem t195446_ok : checkTreeNode 11 72 13 [1,8,10,4,12,3,0,6,5,2] [] [] t195446 = true := by
  decide +kernel
def t195445 : CertTree := (.dual 5 [(1,p 0x1320e61a3148),(1,p 0x294a)] [])
theorem t195445_ok : checkTreeNode 11 72 13 [1,8,10,4,0,3,0,6,5,2] [12] [] t195445 = true := by
  decide +kernel
def t195444 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t195444_ok : checkTreeNode 11 72 13 [1,8,0,4,0,3,12,6,5,2] [10] [] t195444 = true := by
  decide +kernel
def t195443 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t195443_ok : checkTreeNode 11 72 13 [1,8,0,4,12,3,0,6,5,2] [10] [] t195443 = true := by
  decide +kernel
def t195442 : CertTree := (.dual 5 [(1,p 0x1320e61a3148),(1,p 0x294a)] [])
theorem t195442_ok : checkTreeNode 11 72 13 [1,8,12,4,0,3,0,6,5,2] [10] [] t195442 = true := by
  decide +kernel
def t195441 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t195441_ok : checkTreeNode 11 72 13 [1,8,0,4,0,3,0,6,5,2] [12,10] [] t195441 = true := by
  decide +kernel
def t195440 : CertTree := (.branch false t213985 [(1,t213986),(7,t213987)])
theorem t195440_ok : checkTreeNode 11 72 13 [1,0,10,4,8,3,6,0,5,2] [] [] t195440 = true := by
  dsimp only [t195440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213985_ok,t213986_ok,t213987_ok]
  decide +kernel
def t195439 : CertTree := (.branch false t213982 [(4,t213983),(7,t213984)])
theorem t195439_ok : checkTreeNode 11 72 13 [1,10,8,4,0,3,6,0,5,2] [] [] t195439 = true := by
  dsimp only [t195439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213982_ok,t213983_ok,t213984_ok]
  decide +kernel
def t195438 : CertTree := (.advance 3 6 t213981)
theorem t195438_ok : checkTreeNode 11 72 13 [1,0,8,4,6,3,11,0,5,2] [] [] t195438 = true := by
  dsimp only [t195438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213981_ok]
  decide +kernel
def t195437 : CertTree := (.conflictDup 3 5 7 10)
theorem t195437_ok : checkTreeNode 11 72 13 [1,0,6,4,12,3,8,9,5,2] [] [] t195437 = true := by
  decide +kernel
def t195436 : CertTree := (.conflictDup 1 4 6 9)
theorem t195436_ok : checkTreeNode 11 72 13 [1,12,6,4,0,3,8,9,5,2] [] [] t195436 = true := by
  decide +kernel
def t195435 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195435_ok : checkTreeNode 11 72 13 [1,0,6,4,0,3,8,9,5,2] [12] [] t195435 = true := by
  decide +kernel
def t195434 : CertTree := (.advance 3 5 t213980)
theorem t195434_ok : checkTreeNode 11 72 13 [1,0,6,4,9,3,8,0,5,2] [] [] t195434 = true := by
  dsimp only [t195434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213980_ok]
  decide +kernel
def t195433 : CertTree := (.branch false t213977 [(1,t213978),(6,t213979)])
theorem t195433_ok : checkTreeNode 11 72 13 [1,0,6,4,8,3,0,9,5,2] [] [] t195433 = true := by
  dsimp only [t195433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213977_ok,t213978_ok,t213979_ok]
  decide +kernel
def t166736 : CertTree := (.conflictDup 2 5 7 10)
theorem t166736_ok : checkTreeNode 11 72 12 [1,0,5,10,4,3,9,11,6,2] [] [] t166736 = true := by
  decide +kernel
def t166735 : CertTree := (.conflictDup 0 2 5 7)
theorem t166735_ok : checkTreeNode 11 72 12 [1,11,5,10,4,3,9,0,6,2] [] [] t166735 = true := by
  decide +kernel
def t166734 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166734_ok : checkTreeNode 11 72 12 [1,0,5,10,4,3,9,0,6,2] [11] [] t166734 = true := by
  decide +kernel
def t166733 : CertTree := (.branch false t195481 [(3,t195482),(6,t195483)])
theorem t166733_ok : checkTreeNode 11 72 12 [1,9,5,0,4,3,0,11,6,2] [] [] t166733 = true := by
  dsimp only [t166733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195481_ok,t195482_ok,t195483_ok]
  decide +kernel
def t166732 : CertTree := (.conflictDup 1 3 5 7)
theorem t166732_ok : checkTreeNode 11 72 12 [1,9,5,0,4,3,11,0,6,2] [] [] t166732 = true := by
  decide +kernel
def t166731 : CertTree := (.conflictDup 0 3 3 5)
theorem t166731_ok : checkTreeNode 11 72 12 [1,9,5,11,4,3,0,0,6,2] [] [] t166731 = true := by
  decide +kernel
def t166730 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce5162106)] [])
theorem t166730_ok : checkTreeNode 11 72 12 [1,9,5,0,4,3,0,0,6,2] [11] [] t166730 = true := by
  decide +kernel
def t166729 : CertTree := (.conflictDup 4 7 7 10)
theorem t166729_ok : checkTreeNode 11 72 12 [1,8,5,0,4,3,11,6,10,2] [] [] t166729 = true := by
  decide +kernel
def t166728 : CertTree := (.conflictDup 3 6 7 10)
theorem t166728_ok : checkTreeNode 11 72 12 [1,8,5,11,4,3,0,6,10,2] [] [] t166728 = true := by
  decide +kernel
def t166727 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a2106)] [])
theorem t166727_ok : checkTreeNode 11 72 12 [1,8,5,0,4,3,0,6,10,2] [11] [] t166727 = true := by
  decide +kernel
def t166726 : CertTree := (.branch false t195478 [(1,t195479),(3,t195480)])
theorem t166726_ok : checkTreeNode 11 72 12 [1,0,5,0,4,3,6,11,8,2] [] [] t166726 = true := by
  dsimp only [t166726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195478_ok,t195479_ok,t195480_ok]
  decide +kernel
def t166725 : CertTree := (.dual 10 [(1,p 0x54a41c520c21051a3082)] [])
theorem t166725_ok : checkTreeNode 11 72 12 [1,0,5,11,4,3,6,0,8,2] [] [] t166725 = true := by
  decide +kernel
def t166724 : CertTree := (.advance 0 2 t195477)
theorem t166724_ok : checkTreeNode 11 72 12 [1,11,5,0,4,3,6,0,8,2] [] [] t166724 = true := by
  dsimp only [t166724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195477_ok]
  decide +kernel
def t166723 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t166723_ok : checkTreeNode 11 72 12 [1,0,5,0,4,3,6,0,8,2] [11] [] t166723 = true := by
  decide +kernel
def t166722 : CertTree := (.branch false t195474 [(2,t195475),(3,t195476)])
theorem t166722_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,11,9,8,2] [] [] t166722 = true := by
  dsimp only [t166722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195474_ok,t195475_ok,t195476_ok]
  decide +kernel
def t166721 : CertTree := (.branch false t195471 [(2,t195472),(6,t195473)])
theorem t166721_ok : checkTreeNode 11 72 12 [1,5,0,11,4,3,0,9,8,2] [] [] t166721 = true := by
  dsimp only [t166721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195471_ok,t195472_ok,t195473_ok]
  decide +kernel
def t166720 : CertTree := (.conflictDup 0 3 7 9)
theorem t166720_ok : checkTreeNode 11 72 12 [1,5,11,0,4,3,0,9,8,2] [] [] t166720 = true := by
  decide +kernel
def t166719 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t166719_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,0,9,8,2] [11] [] t166719 = true := by
  decide +kernel
def t166718 : CertTree := (.advance 5 7 t195470)
theorem t166718_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,9,11,8,2] [] [] t166718 = true := by
  dsimp only [t166718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195470_ok]
  decide +kernel
def t166717 : CertTree := (.advance 5 7 t195469)
theorem t166717_ok : checkTreeNode 11 72 12 [1,5,0,11,4,3,9,0,8,2] [] [] t166717 = true := by
  dsimp only [t166717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195469_ok]
  decide +kernel
def t166716 : CertTree := (.conflictDup 1 3 4 7)
theorem t166716_ok : checkTreeNode 11 72 12 [1,5,11,0,4,3,9,0,8,2] [] [] t166716 = true := by
  decide +kernel
def t166715 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t166715_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,9,0,8,2] [11] [] t166715 = true := by
  decide +kernel
def t166714 : CertTree := (.branch false t195466 [(2,t195467),(6,t195468)])
theorem t166714_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,0,11,8,2] [] [] t166714 = true := by
  dsimp only [t166714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195466_ok,t195467_ok,t195468_ok]
  decide +kernel
def t166713 : CertTree := (.branch false t195463 [(2,t195464),(7,t195465)])
theorem t166713_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,11,0,8,2] [] [] t166713 = true := by
  dsimp only [t166713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195463_ok,t195464_ok,t195465_ok]
  decide +kernel
def t166712 : CertTree := (.conflictDup 1 3 3 6)
theorem t166712_ok : checkTreeNode 11 72 12 [1,5,11,9,4,3,0,0,8,2] [] [] t166712 = true := by
  decide +kernel
def t166711 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t166711_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,0,0,8,2] [11] [] t166711 = true := by
  decide +kernel
def t166710 : CertTree := (.branch false t195460 [(3,t195461),(6,t195462)])
theorem t166710_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,0,11,8,2] [] [] t166710 = true := by
  dsimp only [t166710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195460_ok,t195461_ok,t195462_ok]
  decide +kernel
def t166709 : CertTree := (.conflictDup 1 3 5 7)
theorem t166709_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,11,0,8,2] [] [] t166709 = true := by
  decide +kernel
def t166708 : CertTree := (.conflictDup 0 3 3 5)
theorem t166708_ok : checkTreeNode 11 72 12 [1,5,9,11,4,3,0,0,8,2] [] [] t166708 = true := by
  decide +kernel
def t166707 : CertTree := (.dual 2 [(1,p 0x113c73982908)] [])
theorem t166707_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,0,0,8,2] [11] [] t166707 = true := by
  decide +kernel
def t166706 : CertTree := (.branch false t195457 [(3,t195458),(6,t195459)])
theorem t166706_ok : checkTreeNode 11 72 12 [1,5,10,0,4,3,0,8,9,2] [] [] t166706 = true := by
  dsimp only [t166706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195457_ok,t195458_ok,t195459_ok]
  decide +kernel
def t166705 : CertTree := (.conflictDup 4 7 7 9)
theorem t166705_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,11,8,10,2] [] [] t166705 = true := by
  decide +kernel
def t166704 : CertTree := (.conflictDup 2 4 7 10)
theorem t166704_ok : checkTreeNode 11 72 12 [1,5,11,9,4,3,0,8,10,2] [] [] t166704 = true := by
  decide +kernel
def t166703 : CertTree := (.dual 10003 [(667,p 0xa94730939441c834618830c2),(666,p 0x1e39cc1c318818c2)] [])
theorem t166703_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,0,8,10,2] [11] [] t166703 = true := by
  decide +kernel
def t166702 : CertTree := (.conflictDup 4 7 7 9)
theorem t166702_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,11,8,10,2] [] [] t166702 = true := by
  decide +kernel
def t166701 : CertTree := (.conflictDup 2 4 7 10)
theorem t166701_ok : checkTreeNode 11 72 12 [1,5,9,11,4,3,0,8,10,2] [] [] t166701 = true := by
  decide +kernel
def t166700 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a2106)] [])
theorem t166700_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,0,8,10,2] [11] [] t166700 = true := by
  decide +kernel
def t166699 : CertTree := (.conflictDup 5 7 8 10)
theorem t166699_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,10,8,11,2] [] [] t166699 = true := by
  decide +kernel
def t166698 : CertTree := (.conflictDup 3 6 6 8)
theorem t166698_ok : checkTreeNode 11 72 12 [1,5,9,11,4,3,10,8,0,2] [] [] t166698 = true := by
  decide +kernel
def t166697 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t166697_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,10,8,0,2] [11] [] t166697 = true := by
  decide +kernel
def t166696 : CertTree := (.advance 8 10 t195456)
theorem t166696_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,8,9,10,2] [] [] t166696 = true := by
  dsimp only [t166696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195456_ok]
  decide +kernel
def t166695 : CertTree := (.branch false t195453 [(2,t195454),(8,t195455)])
theorem t166695_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,8,10,0,2] [] [] t166695 = true := by
  dsimp only [t166695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195453_ok,t195454_ok,t195455_ok]
  decide +kernel
def t166694 : CertTree := (.advance 3 5 t195452)
theorem t166694_ok : checkTreeNode 11 72 12 [1,5,0,8,4,3,0,10,9,2] [] [] t166694 = true := by
  dsimp only [t166694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195452_ok]
  decide +kernel
def t166693 : CertTree := (.conflictDup 5 7 8 10)
theorem t166693_ok : checkTreeNode 11 72 12 [1,5,0,8,4,3,10,9,11,2] [] [] t166693 = true := by
  decide +kernel
def t166692 : CertTree := (.conflictDup 2 4 6 8)
theorem t166692_ok : checkTreeNode 11 72 12 [1,5,11,8,4,3,10,9,0,2] [] [] t166692 = true := by
  decide +kernel
def t166691 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166691_ok : checkTreeNode 11 72 12 [1,5,0,8,4,3,10,9,0,2] [11] [] t166691 = true := by
  decide +kernel
def t166690 : CertTree := (.branch false t195449 [(3,t195450),(6,t195451)])
theorem t166690_ok : checkTreeNode 11 72 12 [1,5,8,0,4,3,0,10,9,2] [] [] t166690 = true := by
  dsimp only [t166690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195449_ok,t195450_ok,t195451_ok]
  decide +kernel
def t166689 : CertTree := (.conflictDup 0 3 5 7)
theorem t166689_ok : checkTreeNode 11 72 12 [1,5,8,0,4,3,11,9,10,2] [] [] t166689 = true := by
  decide +kernel
def t166688 : CertTree := (.conflictDup 2 4 7 9)
theorem t166688_ok : checkTreeNode 11 72 12 [1,5,8,11,4,3,0,9,10,2] [] [] t166688 = true := by
  decide +kernel
def t166687 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t166687_ok : checkTreeNode 11 72 12 [1,5,8,0,4,3,0,9,10,2] [11] [] t166687 = true := by
  decide +kernel
def t166686 : CertTree := (.conflictDup 1 3 8 10)
theorem t166686_ok : checkTreeNode 11 72 12 [1,5,8,0,4,3,9,10,11,2] [] [] t166686 = true := by
  decide +kernel
def t166685 : CertTree := (.conflictDup 2 4 6 8)
theorem t166685_ok : checkTreeNode 11 72 12 [1,5,8,11,4,3,9,10,0,2] [] [] t166685 = true := by
  decide +kernel
def t166684 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t166684_ok : checkTreeNode 11 72 12 [1,5,8,0,4,3,9,10,0,2] [11] [] t166684 = true := by
  decide +kernel
def t166683 : CertTree := (.advance 2 4 t195448)
theorem t166683_ok : checkTreeNode 11 72 12 [1,9,8,4,0,3,0,6,5,2] [] [] t166683 = true := by
  dsimp only [t166683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195448_ok]
  decide +kernel
def t166682 : CertTree := (.branch false t195445 [(4,t195446),(6,t195447)])
theorem t166682_ok : checkTreeNode 11 72 12 [1,8,10,4,0,3,0,6,5,2] [] [] t166682 = true := by
  dsimp only [t166682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195445_ok,t195446_ok,t195447_ok]
  decide +kernel
def t166681 : CertTree := (.branch false t195441 [(2,t195442),(4,t195443),(6,t195444)])
theorem t166681_ok : checkTreeNode 11 72 12 [1,8,0,4,0,3,0,6,5,2] [10] [] t166681 = true := by
  dsimp only [t166681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195441_ok,t195442_ok,t195443_ok,t195444_ok]
  decide +kernel
def t166680 : CertTree := (.advance 3 5 t195440)
theorem t166680_ok : checkTreeNode 11 72 12 [1,0,10,4,8,3,6,0,5,2] [] [] t166680 = true := by
  dsimp only [t166680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195440_ok]
  decide +kernel
def t166679 : CertTree := (.conflictDup 3 5 7 9)
theorem t166679_ok : checkTreeNode 11 72 12 [1,0,8,4,11,3,6,10,5,2] [] [] t166679 = true := by
  decide +kernel
def t166678 : CertTree := (.conflictDup 1 4 6 10)
theorem t166678_ok : checkTreeNode 11 72 12 [1,11,8,4,0,3,6,10,5,2] [] [] t166678 = true := by
  decide +kernel
def t166677 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t166677_ok : checkTreeNode 11 72 12 [1,0,8,4,0,3,6,10,5,2] [11] [] t166677 = true := by
  decide +kernel
def t166676 : CertTree := (.conflictDup 2 5 6 9)
theorem t166676_ok : checkTreeNode 11 72 12 [1,0,8,4,10,3,6,11,5,2] [] [] t166676 = true := by
  decide +kernel
def t166675 : CertTree := (.conflictDup 1 3 4 7)
theorem t166675_ok : checkTreeNode 11 72 12 [1,11,8,4,10,3,6,0,5,2] [] [] t166675 = true := by
  decide +kernel
def t166674 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166674_ok : checkTreeNode 11 72 12 [1,0,8,4,10,3,6,0,5,2] [11] [] t166674 = true := by
  decide +kernel
def t166673 : CertTree := (.advance 2 4 t195439)
theorem t166673_ok : checkTreeNode 11 72 12 [1,10,8,4,0,3,6,0,5,2] [] [] t166673 = true := by
  dsimp only [t166673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195439_ok]
  decide +kernel
def t166672 : CertTree := (.conflictDup 2 5 7 10)
theorem t166672_ok : checkTreeNode 11 72 12 [1,0,8,4,6,3,0,11,5,2] [] [] t166672 = true := by
  decide +kernel
def t166671 : CertTree := (.advance 2 4 t195438)
theorem t166671_ok : checkTreeNode 11 72 12 [1,0,8,4,6,3,11,0,5,2] [] [] t166671 = true := by
  dsimp only [t166671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195438_ok]
  decide +kernel
def t166670 : CertTree := (.conflictDup 0 2 2 4)
theorem t166670_ok : checkTreeNode 11 72 12 [1,11,8,4,6,3,0,0,5,2] [] [] t166670 = true := by
  decide +kernel
def t166669 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t166669_ok : checkTreeNode 11 72 12 [1,0,8,4,6,3,0,0,5,2] [11] [] t166669 = true := by
  decide +kernel
def t166668 : CertTree := (.conflictDup 3 5 7 10)
theorem t166668_ok : checkTreeNode 11 72 12 [1,0,6,4,11,3,9,8,5,2] [] [] t166668 = true := by
  decide +kernel
def t166667 : CertTree := (.conflictDup 0 4 6 9)
theorem t166667_ok : checkTreeNode 11 72 12 [1,11,6,4,0,3,9,8,5,2] [] [] t166667 = true := by
  decide +kernel
def t166666 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t166666_ok : checkTreeNode 11 72 12 [1,0,6,4,0,3,9,8,5,2] [11] [] t166666 = true := by
  decide +kernel
def t166665 : CertTree := (.branch false t195435 [(1,t195436),(4,t195437)])
theorem t166665_ok : checkTreeNode 11 72 12 [1,0,6,4,0,3,8,9,5,2] [] [] t166665 = true := by
  dsimp only [t166665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195435_ok,t195436_ok,t195437_ok]
  decide +kernel
def t166664 : CertTree := (.advance 4 6 t195434)
theorem t166664_ok : checkTreeNode 11 72 12 [1,0,6,4,9,3,8,0,5,2] [] [] t166664 = true := by
  dsimp only [t166664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195434_ok]
  decide +kernel
def t166663 : CertTree := (.advance 3 5 t195433)
theorem t166663_ok : checkTreeNode 11 72 12 [1,0,6,4,8,3,0,9,5,2] [] [] t166663 = true := by
  dsimp only [t166663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195433_ok]
  decide +kernel
def t166662 : CertTree := (.conflictDup 1 4 7 10)
theorem t166662_ok : checkTreeNode 11 72 12 [1,8,6,4,0,3,0,11,5,2] [] [] t166662 = true := by
  decide +kernel
def t166661 : CertTree := (.conflictDup 1 3 5 7)
theorem t166661_ok : checkTreeNode 11 72 12 [1,8,6,4,0,3,11,0,5,2] [] [] t166661 = true := by
  decide +kernel
def t166660 : CertTree := (.conflictDup 1 3 4 6)
theorem t166660_ok : checkTreeNode 11 72 12 [1,8,6,4,11,3,0,0,5,2] [] [] t166660 = true := by
  decide +kernel
def t166659 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t166659_ok : checkTreeNode 11 72 12 [1,8,6,4,0,3,0,0,5,2] [11] [] t166659 = true := by
  decide +kernel
def t130178 : CertTree := (.conflictDup 4 7 7 10)
theorem t130178_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,10,9,6,2] [] [] t130178 = true := by
  decide +kernel
def t130177 : CertTree := (.conflictDup 3 6 7 10)
theorem t130177_ok : checkTreeNode 11 72 11 [1,0,5,10,4,3,0,9,6,2] [] [] t130177 = true := by
  decide +kernel
def t130176 : CertTree := (.conflictDup 1 3 7 9)
theorem t130176_ok : checkTreeNode 11 72 11 [1,10,5,0,4,3,0,9,6,2] [] [] t130176 = true := by
  decide +kernel
def t130175 : CertTree := (.dual 5000 [(156,p 0x1528e610728d18830e1882),(625,p 0x111ce60e728d14830e1882),(469,p 0x1e39cc14840e1882)] [])
theorem t130175_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,0,9,6,2] [10] [] t130175 = true := by
  decide +kernel
def t130174 : CertTree := (.conflictDup 4 7 7 9)
theorem t130174_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,9,10,6,2] [] [] t130174 = true := by
  decide +kernel
def t130173 : CertTree := (.branch false t166734 [(1,t166735),(7,t166736)])
theorem t130173_ok : checkTreeNode 11 72 11 [1,0,5,10,4,3,9,0,6,2] [] [] t130173 = true := by
  dsimp only [t130173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166734_ok,t166735_ok,t166736_ok]
  decide +kernel
def t130172 : CertTree := (.conflictDup 0 3 4 7)
theorem t130172_ok : checkTreeNode 11 72 11 [1,10,5,0,4,3,9,0,6,2] [] [] t130172 = true := by
  decide +kernel
def t130171 : CertTree := (.dual 10006 [(556,p 0x2a520e290614828f1c831a3082),(1111,p 0x521014840e1882)] [])
theorem t130171_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,9,0,6,2] [10] [] t130171 = true := by
  decide +kernel
def t130170 : CertTree := (.conflictDup 2 5 7 10)
theorem t130170_ok : checkTreeNode 11 72 11 [1,0,5,9,4,3,0,10,6,2] [] [] t130170 = true := by
  decide +kernel
def t130169 : CertTree := (.conflictDup 3 5 5 7)
theorem t130169_ok : checkTreeNode 11 72 11 [1,0,5,9,4,3,10,0,6,2] [] [] t130169 = true := by
  decide +kernel
def t130168 : CertTree := (.conflictDup 0 3 3 6)
theorem t130168_ok : checkTreeNode 11 72 11 [1,10,5,9,4,3,0,0,6,2] [] [] t130168 = true := by
  decide +kernel
def t130167 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t130167_ok : checkTreeNode 11 72 11 [1,0,5,9,4,3,0,0,6,2] [10] [] t130167 = true := by
  decide +kernel
def t130166 : CertTree := (.branch false t166730 [(3,t166731),(6,t166732),(7,t166733)])
theorem t130166_ok : checkTreeNode 11 72 11 [1,9,5,0,4,3,0,0,6,2] [] [] t130166 = true := by
  dsimp only [t130166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166730_ok,t166731_ok,t166732_ok,t166733_ok]
  decide +kernel
def t130165 : CertTree := (.branch false t166727 [(3,t166728),(6,t166729)])
theorem t130165_ok : checkTreeNode 11 72 11 [1,8,5,0,4,3,0,6,10,2] [] [] t130165 = true := by
  dsimp only [t130165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166727_ok,t166728_ok,t166729_ok]
  decide +kernel
def t130164 : CertTree := (.conflictDup 1 3 5 7)
theorem t130164_ok : checkTreeNode 11 72 11 [1,8,5,0,4,3,10,6,0,2] [] [] t130164 = true := by
  decide +kernel
def t130163 : CertTree := (.conflictDup 0 3 3 5)
theorem t130163_ok : checkTreeNode 11 72 11 [1,8,5,10,4,3,0,6,0,2] [] [] t130163 = true := by
  decide +kernel
def t130162 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t130162_ok : checkTreeNode 11 72 11 [1,8,5,0,4,3,0,6,0,2] [10] [] t130162 = true := by
  decide +kernel
def t130161 : CertTree := (.branch false t166723 [(1,t166724),(3,t166725),(7,t166726)])
theorem t130161_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,6,0,8,2] [] [] t130161 = true := by
  dsimp only [t130161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166723_ok,t166724_ok,t166725_ok,t166726_ok]
  decide +kernel
def t130160 : CertTree := (.dual 10000 [(714,p 0xf1c83122082),(1429,p 0x910830e1882)] [])
theorem t130160_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,6,8,10,2] [] [] t130160 = true := by
  decide +kernel
def t130159 : CertTree := (.conflictDup 3 5 6 8)
theorem t130159_ok : checkTreeNode 11 72 11 [1,0,5,10,4,3,6,8,0,2] [] [] t130159 = true := by
  decide +kernel
def t130158 : CertTree := (.dual 20 [(1,p 0x2a5250292714930a49488e41862083102),(5,p 0xa4a42108)] [])
theorem t130158_ok : checkTreeNode 11 72 11 [1,10,5,0,4,3,6,8,0,2] [] [] t130158 = true := by
  decide +kernel
def t130157 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t130157_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,6,8,0,2] [10] [] t130157 = true := by
  decide +kernel
def t130156 : CertTree := (.branch false t166719 [(2,t166720),(3,t166721),(6,t166722)])
theorem t130156_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,0,9,8,2] [] [] t130156 = true := by
  dsimp only [t130156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166719_ok,t166720_ok,t166721_ok,t166722_ok]
  decide +kernel
def t130155 : CertTree := (.branch false t166715 [(2,t166716),(3,t166717),(7,t166718)])
theorem t130155_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,9,0,8,2] [] [] t130155 = true := by
  dsimp only [t130155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166715_ok,t166716_ok,t166717_ok,t166718_ok]
  decide +kernel
def t130154 : CertTree := (.branch false t166711 [(2,t166712),(6,t166713),(7,t166714)])
theorem t130154_ok : checkTreeNode 11 72 11 [1,5,0,9,4,3,0,0,8,2] [] [] t130154 = true := by
  dsimp only [t130154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166711_ok,t166712_ok,t166713_ok,t166714_ok]
  decide +kernel
def t130153 : CertTree := (.branch false t166707 [(3,t166708),(6,t166709),(7,t166710)])
theorem t130153_ok : checkTreeNode 11 72 11 [1,5,9,0,4,3,0,0,8,2] [] [] t130153 = true := by
  dsimp only [t130153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166707_ok,t166708_ok,t166709_ok,t166710_ok]
  decide +kernel
def t130152 : CertTree := (.conflictDup 4 7 7 9)
theorem t130152_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,10,8,9,2] [] [] t130152 = true := by
  decide +kernel
def t130151 : CertTree := (.conflictDup 3 6 7 9)
theorem t130151_ok : checkTreeNode 11 72 11 [1,5,0,10,4,3,0,8,9,2] [] [] t130151 = true := by
  decide +kernel
def t130150 : CertTree := (.advance 8 10 t166706)
theorem t130150_ok : checkTreeNode 11 72 11 [1,5,10,0,4,3,0,8,9,2] [] [] t130150 = true := by
  dsimp only [t130150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166706_ok]
  decide +kernel
def t130149 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t130149_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,0,8,9,2] [10] [] t130149 = true := by
  decide +kernel
def t130148 : CertTree := (.conflictDup 5 7 8 10)
theorem t130148_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,9,8,10,2] [] [] t130148 = true := by
  decide +kernel
def t130147 : CertTree := (.conflictDup 3 6 6 8)
theorem t130147_ok : checkTreeNode 11 72 11 [1,5,0,10,4,3,9,8,0,2] [] [] t130147 = true := by
  decide +kernel
def t130146 : CertTree := (.conflictDup 0 3 4 7)
theorem t130146_ok : checkTreeNode 11 72 11 [1,5,10,0,4,3,9,8,0,2] [] [] t130146 = true := by
  decide +kernel
def t130145 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t130145_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,9,8,0,2] [10] [] t130145 = true := by
  decide +kernel
def t130144 : CertTree := (.branch false t166703 [(2,t166704),(6,t166705)])
theorem t130144_ok : checkTreeNode 11 72 11 [1,5,0,9,4,3,0,8,10,2] [] [] t130144 = true := by
  dsimp only [t130144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166703_ok,t166704_ok,t166705_ok]
  decide +kernel
def t130143 : CertTree := (.conflictDup 3 5 5 7)
theorem t130143_ok : checkTreeNode 11 72 11 [1,5,0,9,4,3,10,8,0,2] [] [] t130143 = true := by
  decide +kernel
def t130142 : CertTree := (.conflictDup 0 3 3 6)
theorem t130142_ok : checkTreeNode 11 72 11 [1,5,10,9,4,3,0,8,0,2] [] [] t130142 = true := by
  decide +kernel
def t130141 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t130141_ok : checkTreeNode 11 72 11 [1,5,0,9,4,3,0,8,0,2] [10] [] t130141 = true := by
  decide +kernel
def t130140 : CertTree := (.branch false t166700 [(3,t166701),(6,t166702)])
theorem t130140_ok : checkTreeNode 11 72 11 [1,5,9,0,4,3,0,8,10,2] [] [] t130140 = true := by
  dsimp only [t130140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166700_ok,t166701_ok,t166702_ok]
  decide +kernel
def t130139 : CertTree := (.branch false t166697 [(3,t166698),(8,t166699)])
theorem t130139_ok : checkTreeNode 11 72 11 [1,5,9,0,4,3,10,8,0,2] [] [] t130139 = true := by
  dsimp only [t130139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166697_ok,t166698_ok,t166699_ok]
  decide +kernel
def t130138 : CertTree := (.conflictDup 1 3 3 5)
theorem t130138_ok : checkTreeNode 11 72 11 [1,5,9,10,4,3,0,8,0,2] [] [] t130138 = true := by
  decide +kernel
def t130137 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t130137_ok : checkTreeNode 11 72 11 [1,5,9,0,4,3,0,8,0,2] [10] [] t130137 = true := by
  decide +kernel
def t130136 : CertTree := (.advance 5 7 t166696)
theorem t130136_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,8,9,10,2] [] [] t130136 = true := by
  dsimp only [t130136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166696_ok]
  decide +kernel
def t130135 : CertTree := (.conflictDup 3 6 6 8)
theorem t130135_ok : checkTreeNode 11 72 11 [1,5,0,10,4,3,8,9,0,2] [] [] t130135 = true := by
  decide +kernel
def t130134 : CertTree := (.conflictDup 1 3 4 7)
theorem t130134_ok : checkTreeNode 11 72 11 [1,5,10,0,4,3,8,9,0,2] [] [] t130134 = true := by
  decide +kernel
def t130133 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t130133_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,8,9,0,2] [10] [] t130133 = true := by
  decide +kernel
def t130132 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t130132_ok : checkTreeNode 11 72 11 [1,5,0,9,4,3,8,0,10,2] [] [] t130132 = true := by
  decide +kernel
def t130131 : CertTree := (.advance 5 7 t166695)
theorem t130131_ok : checkTreeNode 11 72 11 [1,5,0,9,4,3,8,10,0,2] [] [] t130131 = true := by
  dsimp only [t130131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166695_ok]
  decide +kernel
def t130130 : CertTree := (.conflictDup 1 3 4 7)
theorem t130130_ok : checkTreeNode 11 72 11 [1,5,10,9,4,3,8,0,0,2] [] [] t130130 = true := by
  decide +kernel
def t130129 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t130129_ok : checkTreeNode 11 72 11 [1,5,0,9,4,3,8,0,0,2] [10] [] t130129 = true := by
  decide +kernel
def t130128 : CertTree := (.advance 8 10 t166694)
theorem t130128_ok : checkTreeNode 11 72 11 [1,5,0,8,4,3,0,10,9,2] [] [] t130128 = true := by
  dsimp only [t130128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166694_ok]
  decide +kernel
def t130127 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t130127_ok : checkTreeNode 11 72 11 [1,5,0,8,4,3,10,0,9,2] [] [] t130127 = true := by
  decide +kernel
def t130126 : CertTree := (.conflictDup 1 3 3 6)
theorem t130126_ok : checkTreeNode 11 72 11 [1,5,10,8,4,3,0,0,9,2] [] [] t130126 = true := by
  decide +kernel
def t130125 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t130125_ok : checkTreeNode 11 72 11 [1,5,0,8,4,3,0,0,9,2] [10] [] t130125 = true := by
  decide +kernel
def t130124 : CertTree := (.conflictDup 3 5 8 10)
theorem t130124_ok : checkTreeNode 11 72 11 [1,5,0,8,4,3,0,9,10,2] [] [] t130124 = true := by
  decide +kernel
def t130123 : CertTree := (.branch false t166691 [(2,t166692),(8,t166693)])
theorem t130123_ok : checkTreeNode 11 72 11 [1,5,0,8,4,3,10,9,0,2] [] [] t130123 = true := by
  dsimp only [t130123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166691_ok,t166692_ok,t166693_ok]
  decide +kernel
def t130122 : CertTree := (.conflictDup 1 3 3 6)
theorem t130122_ok : checkTreeNode 11 72 11 [1,5,10,8,4,3,0,9,0,2] [] [] t130122 = true := by
  decide +kernel
def t130121 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t130121_ok : checkTreeNode 11 72 11 [1,5,0,8,4,3,0,9,0,2] [10] [] t130121 = true := by
  decide +kernel
def t130120 : CertTree := (.advance 8 10 t166690)
theorem t130120_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,0,10,9,2] [] [] t130120 = true := by
  dsimp only [t130120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166690_ok]
  decide +kernel
def t130119 : CertTree := (.conflictDup 1 3 5 7)
theorem t130119_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,10,0,9,2] [] [] t130119 = true := by
  decide +kernel
def t130118 : CertTree := (.conflictDup 0 3 3 5)
theorem t130118_ok : checkTreeNode 11 72 11 [1,5,8,10,4,3,0,0,9,2] [] [] t130118 = true := by
  decide +kernel
def t130117 : CertTree := (.dual 2 [(1,p 0x111ce7122106),(1,p 0x2239ce)] [])
theorem t130117_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,0,0,9,2] [10] [] t130117 = true := by
  decide +kernel
def t130116 : CertTree := (.branch false t166687 [(3,t166688),(6,t166689)])
theorem t130116_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,0,9,10,2] [] [] t130116 = true := by
  dsimp only [t130116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166687_ok,t166688_ok,t166689_ok]
  decide +kernel
def t130115 : CertTree := (.conflictDup 1 3 5 7)
theorem t130115_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,10,9,0,2] [] [] t130115 = true := by
  decide +kernel
def t130114 : CertTree := (.conflictDup 0 3 3 5)
theorem t130114_ok : checkTreeNode 11 72 11 [1,5,8,10,4,3,0,9,0,2] [] [] t130114 = true := by
  decide +kernel
def t130113 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t130113_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,0,9,0,2] [10] [] t130113 = true := by
  decide +kernel
def t130112 : CertTree := (.conflictDup 5 7 8 10)
theorem t130112_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,9,0,10,2] [] [] t130112 = true := by
  decide +kernel
def t130111 : CertTree := (.branch false t166684 [(3,t166685),(8,t166686)])
theorem t130111_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,9,10,0,2] [] [] t130111 = true := by
  dsimp only [t130111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166684_ok,t166685_ok,t166686_ok]
  decide +kernel
def t130110 : CertTree := (.conflictDup 0 3 3 5)
theorem t130110_ok : checkTreeNode 11 72 11 [1,5,8,10,4,3,9,0,0,2] [] [] t130110 = true := by
  decide +kernel
def t130109 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t130109_ok : checkTreeNode 11 72 11 [1,5,8,0,4,3,9,0,0,2] [10] [] t130109 = true := by
  decide +kernel
def t130108 : CertTree := (.advance 7 9 t166683)
theorem t130108_ok : checkTreeNode 11 72 11 [1,9,8,4,0,3,0,6,5,2] [] [] t130108 = true := by
  dsimp only [t130108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166683_ok]
  decide +kernel
def t130107 : CertTree := (.conflictDup 5 7 7 10)
theorem t130107_ok : checkTreeNode 11 72 11 [1,8,0,4,0,3,10,6,5,2] [] [] t130107 = true := by
  decide +kernel
def t130106 : CertTree := (.conflictDup 4 6 7 10)
theorem t130106_ok : checkTreeNode 11 72 11 [1,8,0,4,10,3,0,6,5,2] [] [] t130106 = true := by
  decide +kernel
def t130105 : CertTree := (.advance 7 9 t166682)
theorem t130105_ok : checkTreeNode 11 72 11 [1,8,10,4,0,3,0,6,5,2] [] [] t130105 = true := by
  dsimp only [t130105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166682_ok]
  decide +kernel
def t130104 : CertTree := (.advance 7 9 t166681)
theorem t130104_ok : checkTreeNode 11 72 11 [1,8,0,4,0,3,0,6,5,2] [10] [] t130104 = true := by
  dsimp only [t130104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166681_ok]
  decide +kernel
def t130103 : CertTree := (.conflictDup 4 7 7 10)
theorem t130103_ok : checkTreeNode 11 72 11 [1,0,0,4,8,3,6,10,5,2] [] [] t130103 = true := by
  decide +kernel
def t130102 : CertTree := (.advance 4 6 t166680)
theorem t130102_ok : checkTreeNode 11 72 11 [1,0,10,4,8,3,6,0,5,2] [] [] t130102 = true := by
  dsimp only [t130102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166680_ok]
  decide +kernel
def t130101 : CertTree := (.conflictDup 0 2 4 6)
theorem t130101_ok : checkTreeNode 11 72 11 [1,10,0,4,8,3,6,0,5,2] [] [] t130101 = true := by
  decide +kernel
def t130100 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t130100_ok : checkTreeNode 11 72 11 [1,0,0,4,8,3,6,0,5,2] [10] [] t130100 = true := by
  decide +kernel
def t130099 : CertTree := (.branch false t166677 [(1,t166678),(4,t166679)])
theorem t130099_ok : checkTreeNode 11 72 11 [1,0,8,4,0,3,6,10,5,2] [] [] t130099 = true := by
  dsimp only [t130099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166677_ok,t166678_ok,t166679_ok]
  decide +kernel
def t130098 : CertTree := (.branch false t166674 [(1,t166675),(7,t166676)])
theorem t130098_ok : checkTreeNode 11 72 11 [1,0,8,4,10,3,6,0,5,2] [] [] t130098 = true := by
  dsimp only [t130098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166674_ok,t166675_ok,t166676_ok]
  decide +kernel
def t130097 : CertTree := (.advance 0 2 t166673)
theorem t130097_ok : checkTreeNode 11 72 11 [1,10,8,4,0,3,6,0,5,2] [] [] t130097 = true := by
  dsimp only [t130097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166673_ok]
  decide +kernel
def t130096 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t130096_ok : checkTreeNode 11 72 11 [1,0,8,4,0,3,6,0,5,2] [10] [] t130096 = true := by
  decide +kernel
def t130095 : CertTree := (.branch false t166669 [(1,t166670),(6,t166671),(7,t166672)])
theorem t130095_ok : checkTreeNode 11 72 11 [1,0,8,4,6,3,0,0,5,2] [] [] t130095 = true := by
  dsimp only [t130095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166669_ok,t166670_ok,t166671_ok,t166672_ok]
  decide +kernel
def t130094 : CertTree := (.branch false t166666 [(1,t166667),(4,t166668)])
theorem t130094_ok : checkTreeNode 11 72 11 [1,0,6,4,0,3,9,8,5,2] [] [] t130094 = true := by
  dsimp only [t130094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166666_ok,t166667_ok,t166668_ok]
  decide +kernel
def t130093 : CertTree := (.advance 5 7 t166665)
theorem t130093_ok : checkTreeNode 11 72 11 [1,0,6,4,0,3,8,9,5,2] [] [] t130093 = true := by
  dsimp only [t130093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166665_ok]
  decide +kernel
def t130092 : CertTree := (.advance 5 7 t166664)
theorem t130092_ok : checkTreeNode 11 72 11 [1,0,6,4,9,3,8,0,5,2] [] [] t130092 = true := by
  dsimp only [t130092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166664_ok]
  decide +kernel
def t130091 : CertTree := (.advance 4 6 t166663)
theorem t130091_ok : checkTreeNode 11 72 11 [1,0,6,4,8,3,0,9,5,2] [] [] t130091 = true := by
  dsimp only [t130091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166663_ok]
  decide +kernel
def t130090 : CertTree := (.branch false t166659 [(4,t166660),(6,t166661),(7,t166662)])
theorem t130090_ok : checkTreeNode 11 72 11 [1,8,6,4,0,3,0,0,5,2] [] [] t130090 = true := by
  dsimp only [t130090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166659_ok,t166660_ok,t166661_ok,t166662_ok]
  decide +kernel
def t90558 : CertTree := (.branch false t130175 [(1,t130176),(3,t130177),(6,t130178)])
theorem t90558_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,0,9,6,2] [] [] t90558 = true := by
  dsimp only [t90558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130175_ok,t130176_ok,t130177_ok,t130178_ok]
  decide +kernel
def t90557 : CertTree := (.branch false t130171 [(1,t130172),(3,t130173),(7,t130174)])
theorem t90557_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,9,0,6,2] [] [] t90557 = true := by
  dsimp only [t90557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130171_ok,t130172_ok,t130173_ok,t130174_ok]
  decide +kernel
def t90556 : CertTree := (.branch false t130167 [(1,t130168),(6,t130169),(7,t130170)])
theorem t90556_ok : checkTreeNode 11 72 10 [1,0,5,9,4,3,0,0,6,2] [] [] t90556 = true := by
  dsimp only [t90556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130167_ok,t130168_ok,t130169_ok,t130170_ok]
  decide +kernel
def t90555 : CertTree := (.advance 0 2 t130166)
theorem t90555_ok : checkTreeNode 11 72 10 [1,9,5,0,4,3,0,0,6,2] [] [] t90555 = true := by
  dsimp only [t90555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130166_ok]
  decide +kernel
def t90554 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t90554_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,0,0,6,2] [9] [] t90554 = true := by
  decide +kernel
def t90553 : CertTree := (.conflictDup 4 7 7 10)
theorem t90553_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,9,6,8,2] [] [] t90553 = true := by
  decide +kernel
def t90552 : CertTree := (.conflictDup 3 6 7 10)
theorem t90552_ok : checkTreeNode 11 72 10 [1,0,5,9,4,3,0,6,8,2] [] [] t90552 = true := by
  decide +kernel
def t90551 : CertTree := (.conflictDup 0 2 8 10)
theorem t90551_ok : checkTreeNode 11 72 10 [1,9,5,0,4,3,0,6,8,2] [] [] t90551 = true := by
  decide +kernel
def t90550 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t90550_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,0,6,8,2] [9] [] t90550 = true := by
  decide +kernel
def t90549 : CertTree := (.conflictDup 5 7 8 10)
theorem t90549_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,8,6,9,2] [] [] t90549 = true := by
  decide +kernel
def t90548 : CertTree := (.conflictDup 2 4 6 8)
theorem t90548_ok : checkTreeNode 11 72 10 [1,0,5,9,4,3,8,6,0,2] [] [] t90548 = true := by
  decide +kernel
def t90547 : CertTree := (.conflictDup 1 3 6 8)
theorem t90547_ok : checkTreeNode 11 72 10 [1,9,5,0,4,3,8,6,0,2] [] [] t90547 = true := by
  decide +kernel
def t90546 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t90546_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,8,6,0,2] [9] [] t90546 = true := by
  decide +kernel
def t90545 : CertTree := (.conflictDup 2 5 7 10)
theorem t90545_ok : checkTreeNode 11 72 10 [1,0,5,8,4,3,0,6,9,2] [] [] t90545 = true := by
  decide +kernel
def t90544 : CertTree := (.conflictDup 3 6 6 8)
theorem t90544_ok : checkTreeNode 11 72 10 [1,0,5,8,4,3,9,6,0,2] [] [] t90544 = true := by
  decide +kernel
def t90543 : CertTree := (.conflictDup 0 3 3 6)
theorem t90543_ok : checkTreeNode 11 72 10 [1,9,5,8,4,3,0,6,0,2] [] [] t90543 = true := by
  decide +kernel
def t90542 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t90542_ok : checkTreeNode 11 72 10 [1,0,5,8,4,3,0,6,0,2] [9] [] t90542 = true := by
  decide +kernel
def t90541 : CertTree := (.branch false t130162 [(3,t130163),(6,t130164),(8,t130165)])
theorem t90541_ok : checkTreeNode 11 72 10 [1,8,5,0,4,3,0,6,0,2] [] [] t90541 = true := by
  dsimp only [t90541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130162_ok,t130163_ok,t130164_ok,t130165_ok]
  decide +kernel
def t90540 : CertTree := (.advance 8 10 t130161)
theorem t90540_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,6,0,8,2] [] [] t90540 = true := by
  dsimp only [t90540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130161_ok]
  decide +kernel
def t90539 : CertTree := (.branch false t130157 [(1,t130158),(3,t130159),(8,t130160)])
theorem t90539_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,6,8,0,2] [] [] t90539 = true := by
  dsimp only [t90539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130157_ok,t130158_ok,t130159_ok,t130160_ok]
  decide +kernel
def t90538 : CertTree := (.advance 8 10 t130156)
theorem t90538_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,0,9,8,2] [] [] t90538 = true := by
  dsimp only [t90538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130156_ok]
  decide +kernel
def t90537 : CertTree := (.advance 8 10 t130155)
theorem t90537_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,9,0,8,2] [] [] t90537 = true := by
  dsimp only [t90537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130155_ok]
  decide +kernel
def t90536 : CertTree := (.advance 8 10 t130154)
theorem t90536_ok : checkTreeNode 11 72 10 [1,5,0,9,4,3,0,0,8,2] [] [] t90536 = true := by
  dsimp only [t90536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130154_ok]
  decide +kernel
def t90535 : CertTree := (.advance 8 10 t130153)
theorem t90535_ok : checkTreeNode 11 72 10 [1,5,9,0,4,3,0,0,8,2] [] [] t90535 = true := by
  dsimp only [t90535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130153_ok]
  decide +kernel
def t90534 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t90534_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,0,0,8,2] [9] [] t90534 = true := by
  decide +kernel
def t90533 : CertTree := (.branch false t130149 [(2,t130150),(3,t130151),(6,t130152)])
theorem t90533_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,0,8,9,2] [] [] t90533 = true := by
  dsimp only [t90533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130149_ok,t130150_ok,t130151_ok,t130152_ok]
  decide +kernel
def t90532 : CertTree := (.branch false t130145 [(2,t130146),(3,t130147),(8,t130148)])
theorem t90532_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,9,8,0,2] [] [] t90532 = true := by
  dsimp only [t90532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130145_ok,t130146_ok,t130147_ok,t130148_ok]
  decide +kernel
def t90531 : CertTree := (.branch false t130141 [(2,t130142),(6,t130143),(8,t130144)])
theorem t90531_ok : checkTreeNode 11 72 10 [1,5,0,9,4,3,0,8,0,2] [] [] t90531 = true := by
  dsimp only [t90531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130141_ok,t130142_ok,t130143_ok,t130144_ok]
  decide +kernel
def t90530 : CertTree := (.branch false t130137 [(3,t130138),(6,t130139),(8,t130140)])
theorem t90530_ok : checkTreeNode 11 72 10 [1,5,9,0,4,3,0,8,0,2] [] [] t90530 = true := by
  dsimp only [t90530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130137_ok,t130138_ok,t130139_ok,t130140_ok]
  decide +kernel
def t90529 : CertTree := (.dual 5 [(1,p 0xa94941120e60e728d2c318818c2)] [])
theorem t90529_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,0,8,0,2] [9] [] t90529 = true := by
  decide +kernel
def t90528 : CertTree := (.conflictDup 5 7 8 10)
theorem t90528_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,8,0,9,2] [] [] t90528 = true := by
  decide +kernel
def t90527 : CertTree := (.branch false t130133 [(2,t130134),(3,t130135),(8,t130136)])
theorem t90527_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,8,9,0,2] [] [] t90527 = true := by
  dsimp only [t90527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130133_ok,t130134_ok,t130135_ok,t130136_ok]
  decide +kernel
def t90526 : CertTree := (.branch false t130129 [(2,t130130),(7,t130131),(8,t130132)])
theorem t90526_ok : checkTreeNode 11 72 10 [1,5,0,9,4,3,8,0,0,2] [] [] t90526 = true := by
  dsimp only [t90526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130129_ok,t130130_ok,t130131_ok,t130132_ok]
  decide +kernel
def t90525 : CertTree := (.conflictDup 0 3 4 7)
theorem t90525_ok : checkTreeNode 11 72 10 [1,5,9,0,4,3,8,0,0,2] [] [] t90525 = true := by
  decide +kernel
def t90524 : CertTree := (.dual 9998 [(571,p 0xaaa520e290614828f34618830c2),(858,p 0xa94840d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t90524_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,8,0,0,2] [9] [] t90524 = true := by
  decide +kernel
def t90523 : CertTree := (.branch false t130125 [(2,t130126),(6,t130127),(7,t130128)])
theorem t90523_ok : checkTreeNode 11 72 10 [1,5,0,8,4,3,0,0,9,2] [] [] t90523 = true := by
  dsimp only [t90523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130125_ok,t130126_ok,t130127_ok,t130128_ok]
  decide +kernel
def t90522 : CertTree := (.branch false t130121 [(2,t130122),(6,t130123),(8,t130124)])
theorem t90522_ok : checkTreeNode 11 72 10 [1,5,0,8,4,3,0,9,0,2] [] [] t90522 = true := by
  dsimp only [t90522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130121_ok,t130122_ok,t130123_ok,t130124_ok]
  decide +kernel
def t90521 : CertTree := (.conflictDup 3 5 5 7)
theorem t90521_ok : checkTreeNode 11 72 10 [1,5,0,8,4,3,9,0,0,2] [] [] t90521 = true := by
  decide +kernel
def t90520 : CertTree := (.conflictDup 0 3 3 6)
theorem t90520_ok : checkTreeNode 11 72 10 [1,5,9,8,4,3,0,0,0,2] [] [] t90520 = true := by
  decide +kernel
def t90519 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39439c834618830c2),(858,p 0x5553c739839ca1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t90519_ok : checkTreeNode 11 72 10 [1,5,0,8,4,3,0,0,0,2] [9] [] t90519 = true := by
  decide +kernel
def t90518 : CertTree := (.branch false t130117 [(3,t130118),(6,t130119),(7,t130120)])
theorem t90518_ok : checkTreeNode 11 72 10 [1,5,8,0,4,3,0,0,9,2] [] [] t90518 = true := by
  dsimp only [t90518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130117_ok,t130118_ok,t130119_ok,t130120_ok]
  decide +kernel
def t90517 : CertTree := (.branch false t130113 [(3,t130114),(6,t130115),(8,t130116)])
theorem t90517_ok : checkTreeNode 11 72 10 [1,5,8,0,4,3,0,9,0,2] [] [] t90517 = true := by
  dsimp only [t90517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130113_ok,t130114_ok,t130115_ok,t130116_ok]
  decide +kernel
def t90516 : CertTree := (.branch false t130109 [(3,t130110),(7,t130111),(8,t130112)])
theorem t90516_ok : checkTreeNode 11 72 10 [1,5,8,0,4,3,9,0,0,2] [] [] t90516 = true := by
  dsimp only [t90516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130109_ok,t130110_ok,t130111_ok,t130112_ok]
  decide +kernel
def t90515 : CertTree := (.conflictDup 1 3 3 5)
theorem t90515_ok : checkTreeNode 11 72 10 [1,5,8,9,4,3,0,0,0,2] [] [] t90515 = true := by
  decide +kernel
def t90514 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39478c41862083102),(858,p 0xaaa78e73073943108),(285,p 0x2a4210),(286,p 0x264210)] [])
theorem t90514_ok : checkTreeNode 11 72 10 [1,5,8,0,4,3,0,0,0,2] [9] [] t90514 = true := by
  decide +kernel
def t90513 : CertTree := (.conflictDup 2 4 5 7)
theorem t90513_ok : checkTreeNode 11 72 10 [1,0,8,4,0,3,9,6,5,2] [] [] t90513 = true := by
  decide +kernel
def t90512 : CertTree := (.conflictDup 3 5 7 10)
theorem t90512_ok : checkTreeNode 11 72 10 [1,0,8,4,9,3,0,6,5,2] [] [] t90512 = true := by
  decide +kernel
def t90511 : CertTree := (.advance 0 2 t130108)
theorem t90511_ok : checkTreeNode 11 72 10 [1,9,8,4,0,3,0,6,5,2] [] [] t90511 = true := by
  dsimp only [t90511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130108_ok]
  decide +kernel
def t90510 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t90510_ok : checkTreeNode 11 72 10 [1,0,8,4,0,3,0,6,5,2] [9] [] t90510 = true := by
  decide +kernel
def t90509 : CertTree := (.branch false t130104 [(2,t130105),(4,t130106),(6,t130107)])
theorem t90509_ok : checkTreeNode 11 72 10 [1,8,0,4,0,3,0,6,5,2] [] [] t90509 = true := by
  dsimp only [t90509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130104_ok,t130105_ok,t130106_ok,t130107_ok]
  decide +kernel
def t90508 : CertTree := (.branch false t130100 [(1,t130101),(2,t130102),(7,t130103)])
theorem t90508_ok : checkTreeNode 11 72 10 [1,0,0,4,8,3,6,0,5,2] [] [] t90508 = true := by
  dsimp only [t90508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130100_ok,t130101_ok,t130102_ok,t130103_ok]
  decide +kernel
def t90507 : CertTree := (.branch false t130096 [(1,t130097),(4,t130098),(7,t130099)])
theorem t90507_ok : checkTreeNode 11 72 10 [1,0,8,4,0,3,6,0,5,2] [] [] t90507 = true := by
  dsimp only [t90507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130096_ok,t130097_ok,t130098_ok,t130099_ok]
  decide +kernel
def t90506 : CertTree := (.advance 3 5 t130095)
theorem t90506_ok : checkTreeNode 11 72 10 [1,0,8,4,6,3,0,0,5,2] [] [] t90506 = true := by
  dsimp only [t90506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130095_ok]
  decide +kernel
def t90505 : CertTree := (.advance 2 4 t130094)
theorem t90505_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,9,8,5,2] [] [] t90505 = true := by
  dsimp only [t90505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130094_ok]
  decide +kernel
def t90504 : CertTree := (.conflictDup 3 5 7 9)
theorem t90504_ok : checkTreeNode 11 72 10 [1,0,6,4,9,3,0,8,5,2] [] [] t90504 = true := by
  decide +kernel
def t90503 : CertTree := (.conflictDup 1 3 7 10)
theorem t90503_ok : checkTreeNode 11 72 10 [1,9,6,4,0,3,0,8,5,2] [] [] t90503 = true := by
  decide +kernel
def t90502 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t90502_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,0,8,5,2] [9] [] t90502 = true := by
  decide +kernel
def t90501 : CertTree := (.advance 2 4 t130093)
theorem t90501_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,8,9,5,2] [] [] t90501 = true := by
  dsimp only [t90501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130093_ok]
  decide +kernel
def t90500 : CertTree := (.advance 2 4 t130092)
theorem t90500_ok : checkTreeNode 11 72 10 [1,0,6,4,9,3,8,0,5,2] [] [] t90500 = true := by
  dsimp only [t90500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130092_ok]
  decide +kernel
def t90499 : CertTree := (.conflictDup 0 2 2 4)
theorem t90499_ok : checkTreeNode 11 72 10 [1,9,6,4,0,3,8,0,5,2] [] [] t90499 = true := by
  decide +kernel
def t90498 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t90498_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,8,0,5,2] [9] [] t90498 = true := by
  decide +kernel
def t90497 : CertTree := (.advance 2 4 t130091)
theorem t90497_ok : checkTreeNode 11 72 10 [1,0,6,4,8,3,0,9,5,2] [] [] t90497 = true := by
  dsimp only [t90497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130091_ok]
  decide +kernel
def t90496 : CertTree := (.conflictDup 3 5 5 7)
theorem t90496_ok : checkTreeNode 11 72 10 [1,0,6,4,8,3,9,0,5,2] [] [] t90496 = true := by
  decide +kernel
def t90495 : CertTree := (.conflictDup 1 3 3 6)
theorem t90495_ok : checkTreeNode 11 72 10 [1,9,6,4,8,3,0,0,5,2] [] [] t90495 = true := by
  decide +kernel
def t90494 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t90494_ok : checkTreeNode 11 72 10 [1,0,6,4,8,3,0,0,5,2] [9] [] t90494 = true := by
  decide +kernel
def t90493 : CertTree := (.advance 2 4 t130090)
theorem t90493_ok : checkTreeNode 11 72 10 [1,8,6,4,0,3,0,0,5,2] [] [] t90493 = true := by
  dsimp only [t90493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130090_ok]
  decide +kernel
def t54601 : CertTree := (.branch false t90554 [(1,t90555),(3,t90556),(6,t90557),(7,t90558)])
theorem t54601_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,0,0,6,2] [] [] t54601 = true := by
  dsimp only [t54601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90554_ok,t90555_ok,t90556_ok,t90557_ok,t90558_ok]
  decide +kernel
def t54600 : CertTree := (.branch false t90550 [(1,t90551),(3,t90552),(6,t90553)])
theorem t54600_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,0,6,8,2] [] [] t54600 = true := by
  dsimp only [t54600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90550_ok,t90551_ok,t90552_ok,t90553_ok]
  decide +kernel
def t54599 : CertTree := (.branch false t90546 [(1,t90547),(3,t90548),(8,t90549)])
theorem t54599_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,8,6,0,2] [] [] t54599 = true := by
  dsimp only [t54599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90546_ok,t90547_ok,t90548_ok,t90549_ok]
  decide +kernel
def t54598 : CertTree := (.branch false t90542 [(1,t90543),(6,t90544),(8,t90545)])
theorem t54598_ok : checkTreeNode 11 72 9 [1,0,5,8,4,3,0,6,0,2] [] [] t54598 = true := by
  dsimp only [t54598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90542_ok,t90543_ok,t90544_ok,t90545_ok]
  decide +kernel
def t54597 : CertTree := (.advance 0 2 t90541)
theorem t54597_ok : checkTreeNode 11 72 9 [1,8,5,0,4,3,0,6,0,2] [] [] t54597 = true := by
  dsimp only [t54597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90541_ok]
  decide +kernel
def t54596 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t54596_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,0,6,0,2] [8] [] t54596 = true := by
  decide +kernel
def t54595 : CertTree := (.advance 5 7 t90540)
theorem t54595_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,6,0,8,2] [] [] t54595 = true := by
  dsimp only [t54595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90540_ok]
  decide +kernel
def t54594 : CertTree := (.advance 5 7 t90539)
theorem t54594_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,6,8,0,2] [] [] t54594 = true := by
  dsimp only [t54594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90539_ok]
  decide +kernel
def t54593 : CertTree := (.conflictDup 2 4 4 7)
theorem t54593_ok : checkTreeNode 11 72 9 [1,0,5,8,4,3,6,0,0,2] [] [] t54593 = true := by
  decide +kernel
def t54592 : CertTree := (.conflictDup 0 2 5 7)
theorem t54592_ok : checkTreeNode 11 72 9 [1,8,5,0,4,3,6,0,0,2] [] [] t54592 = true := by
  decide +kernel
def t54591 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t54591_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,6,0,0,2] [8] [] t54591 = true := by
  decide +kernel
def t54590 : CertTree := (.branch false t90534 [(2,t90535),(3,t90536),(6,t90537),(7,t90538)])
theorem t54590_ok : checkTreeNode 11 72 9 [1,5,0,0,4,3,0,0,8,2] [] [] t54590 = true := by
  dsimp only [t54590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90534_ok,t90535_ok,t90536_ok,t90537_ok,t90538_ok]
  decide +kernel
def t54589 : CertTree := (.branch false t90529 [(2,t90530),(3,t90531),(6,t90532),(8,t90533)])
theorem t54589_ok : checkTreeNode 11 72 9 [1,5,0,0,4,3,0,8,0,2] [] [] t54589 = true := by
  dsimp only [t54589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90529_ok,t90530_ok,t90531_ok,t90532_ok,t90533_ok]
  decide +kernel
def t54588 : CertTree := (.branch false t90524 [(2,t90525),(3,t90526),(7,t90527),(8,t90528)])
theorem t54588_ok : checkTreeNode 11 72 9 [1,5,0,0,4,3,8,0,0,2] [] [] t54588 = true := by
  dsimp only [t54588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90524_ok,t90525_ok,t90526_ok,t90527_ok,t90528_ok]
  decide +kernel
def t54587 : CertTree := (.branch false t90519 [(2,t90520),(6,t90521),(7,t90522),(8,t90523)])
theorem t54587_ok : checkTreeNode 11 72 9 [1,5,0,8,4,3,0,0,0,2] [] [] t54587 = true := by
  dsimp only [t54587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90519_ok,t90520_ok,t90521_ok,t90522_ok,t90523_ok]
  decide +kernel
def t54586 : CertTree := (.branch false t90514 [(3,t90515),(6,t90516),(7,t90517),(8,t90518)])
theorem t54586_ok : checkTreeNode 11 72 9 [1,5,8,0,4,3,0,0,0,2] [] [] t54586 = true := by
  dsimp only [t54586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90514_ok,t90515_ok,t90516_ok,t90517_ok,t90518_ok]
  decide +kernel
def t54585 : CertTree := (.dual 9998 [(571,p 0x1555528e614728f34618830c2),(858,p 0x1554f1ce60e728d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t54585_ok : checkTreeNode 11 72 9 [1,5,0,0,4,3,0,0,0,2] [8] [] t54585 = true := by
  decide +kernel
def t54584 : CertTree := (.conflictDup 5 7 7 9)
theorem t54584_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,8,6,5,2] [] [] t54584 = true := by
  decide +kernel
def t54583 : CertTree := (.conflictDup 4 6 7 9)
theorem t54583_ok : checkTreeNode 11 72 9 [1,0,0,4,8,3,0,6,5,2] [] [] t54583 = true := by
  decide +kernel
def t54582 : CertTree := (.branch false t90510 [(1,t90511),(4,t90512),(6,t90513)])
theorem t54582_ok : checkTreeNode 11 72 9 [1,0,8,4,0,3,0,6,5,2] [] [] t54582 = true := by
  dsimp only [t54582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90510_ok,t90511_ok,t90512_ok,t90513_ok]
  decide +kernel
def t54581 : CertTree := (.advance 0 2 t90509)
theorem t54581_ok : checkTreeNode 11 72 9 [1,8,0,4,0,3,0,6,5,2] [] [] t54581 = true := by
  dsimp only [t54581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90509_ok]
  decide +kernel
def t54580 : CertTree := (.dual 8 [(1,p 0x2a49cc3462904922082),(1,p 0x39ce34629048a1082)] [])
theorem t54580_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,0,6,5,2] [8] [] t54580 = true := by
  decide +kernel
def t54579 : CertTree := (.dual 16 [(1,p 0x3c72904922082),(1,p 0x3c62904922082),(1,p 0x3c629048e1882)] [])
theorem t54579_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,6,8,5,2] [] [] t54579 = true := by
  decide +kernel
def t54578 : CertTree := (.advance 5 7 t90508)
theorem t54578_ok : checkTreeNode 11 72 9 [1,0,0,4,8,3,6,0,5,2] [] [] t54578 = true := by
  dsimp only [t54578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90508_ok]
  decide +kernel
def t54577 : CertTree := (.advance 5 7 t90507)
theorem t54577_ok : checkTreeNode 11 72 9 [1,0,8,4,0,3,6,0,5,2] [] [] t54577 = true := by
  dsimp only [t54577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90507_ok]
  decide +kernel
def t54576 : CertTree := (.conflictDup 0 2 5 7)
theorem t54576_ok : checkTreeNode 11 72 9 [1,8,0,4,0,3,6,0,5,2] [] [] t54576 = true := by
  decide +kernel
def t54575 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t54575_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,6,0,5,2] [8] [] t54575 = true := by
  decide +kernel
def t54574 : CertTree := (.conflictDup 3 6 7 9)
theorem t54574_ok : checkTreeNode 11 72 9 [1,0,0,4,6,3,0,8,5,2] [] [] t54574 = true := by
  decide +kernel
def t54573 : CertTree := (.dual 20 [(1,p 0x2a520e290614828a41079a3082),(2,p 0x842048a1082),(3,p 0x842038a1082)] [])
theorem t54573_ok : checkTreeNode 11 72 9 [1,0,0,4,6,3,8,0,5,2] [] [] t54573 = true := by
  decide +kernel
def t54572 : CertTree := (.advance 4 6 t90506)
theorem t54572_ok : checkTreeNode 11 72 9 [1,0,8,4,6,3,0,0,5,2] [] [] t54572 = true := by
  dsimp only [t54572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90506_ok]
  decide +kernel
def t54571 : CertTree := (.conflictDup 0 2 4 6)
theorem t54571_ok : checkTreeNode 11 72 9 [1,8,0,4,6,3,0,0,5,2] [] [] t54571 = true := by
  decide +kernel
def t54570 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t54570_ok : checkTreeNode 11 72 9 [1,0,0,4,6,3,0,0,5,2] [8] [] t54570 = true := by
  decide +kernel
def t54569 : CertTree := (.branch false t90502 [(1,t90503),(4,t90504),(6,t90505)])
theorem t54569_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,0,8,5,2] [] [] t54569 = true := by
  dsimp only [t54569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90502_ok,t90503_ok,t90504_ok,t90505_ok]
  decide +kernel
def t54568 : CertTree := (.branch false t90498 [(1,t90499),(4,t90500),(7,t90501)])
theorem t54568_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,8,0,5,2] [] [] t54568 = true := by
  dsimp only [t54568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90498_ok,t90499_ok,t90500_ok,t90501_ok]
  decide +kernel
def t54567 : CertTree := (.branch false t90494 [(1,t90495),(6,t90496),(7,t90497)])
theorem t54567_ok : checkTreeNode 11 72 9 [1,0,6,4,8,3,0,0,5,2] [] [] t54567 = true := by
  dsimp only [t54567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90494_ok,t90495_ok,t90496_ok,t90497_ok]
  decide +kernel
def t54566 : CertTree := (.advance 0 2 t90493)
theorem t54566_ok : checkTreeNode 11 72 9 [1,8,6,4,0,3,0,0,5,2] [] [] t54566 = true := by
  dsimp only [t54566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90493_ok]
  decide +kernel
def t54565 : CertTree := (.dual 10000 [(385,p 0x55524e61e39481ca3162882),(1153,p 0x55320e61a314814a3122082),(385,p 0x39ce)] [])
theorem t54565_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,0,0,5,2] [8] [] t54565 = true := by
  decide +kernel
def t28102 : CertTree := (.advance 8 10 t54601)
theorem t28102_ok : checkTreeNode 11 72 8 [1,0,5,0,4,3,0,0,6,2] [] [] t28102 = true := by
  dsimp only [t28102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54601_ok]
  decide +kernel
def t28101 : CertTree := (.branch false t54596 [(1,t54597),(3,t54598),(6,t54599),(8,t54600)])
theorem t28101_ok : checkTreeNode 11 72 8 [1,0,5,0,4,3,0,6,0,2] [] [] t28101 = true := by
  dsimp only [t28101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54596_ok,t54597_ok,t54598_ok,t54599_ok,t54600_ok]
  decide +kernel
def t28100 : CertTree := (.branch false t54591 [(1,t54592),(3,t54593),(7,t54594),(8,t54595)])
theorem t28100_ok : checkTreeNode 11 72 8 [1,0,5,0,4,3,6,0,0,2] [] [] t28100 = true := by
  dsimp only [t28100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54591_ok,t54592_ok,t54593_ok,t54594_ok,t54595_ok]
  decide +kernel
def t28099 : CertTree := (.branch false t54585 [(2,t54586),(3,t54587),(6,t54588),(7,t54589),(8,t54590)])
theorem t28099_ok : checkTreeNode 11 72 8 [1,5,0,0,4,3,0,0,0,2] [] [] t28099 = true := by
  dsimp only [t28099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54585_ok,t54586_ok,t54587_ok,t54588_ok,t54589_ok,t54590_ok]
  decide +kernel
def t28098 : CertTree := (.branch false t54580 [(1,t54581),(2,t54582),(4,t54583),(6,t54584)])
theorem t28098_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,0,6,5,2] [] [] t28098 = true := by
  dsimp only [t28098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54580_ok,t54581_ok,t54582_ok,t54583_ok,t54584_ok]
  decide +kernel
def t28097 : CertTree := (.branch false t54575 [(1,t54576),(2,t54577),(4,t54578),(7,t54579)])
theorem t28097_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,6,0,5,2] [] [] t28097 = true := by
  dsimp only [t28097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54575_ok,t54576_ok,t54577_ok,t54578_ok,t54579_ok]
  decide +kernel
def t28096 : CertTree := (.branch false t54570 [(1,t54571),(2,t54572),(6,t54573),(7,t54574)])
theorem t28096_ok : checkTreeNode 11 72 8 [1,0,0,4,6,3,0,0,5,2] [] [] t28096 = true := by
  dsimp only [t28096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54570_ok,t54571_ok,t54572_ok,t54573_ok,t54574_ok]
  decide +kernel
def t28095 : CertTree := (.branch false t54565 [(1,t54566),(4,t54567),(6,t54568),(7,t54569)])
theorem t28095_ok : checkTreeNode 11 72 8 [1,0,6,4,0,3,0,0,5,2] [] [] t28095 = true := by
  dsimp only [t28095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54565_ok,t54566_ok,t54567_ok,t54568_ok,t54569_ok]
  decide +kernel
def t11652 : CertTree := (.advance 4 6 t28102)
theorem t11652_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,0,6,2] [] [] t11652 = true := by
  dsimp only [t11652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28102_ok]
  decide +kernel
def t11651 : CertTree := (.advance 4 6 t28101)
theorem t11651_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,6,0,2] [] [] t11651 = true := by
  dsimp only [t11651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28101_ok]
  decide +kernel
def t11650 : CertTree := (.advance 4 6 t28100)
theorem t11650_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,6,0,0,2] [] [] t11650 = true := by
  dsimp only [t11650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28100_ok]
  decide +kernel
def t11649 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11649_ok : checkTreeNode 11 72 7 [1,0,5,6,4,3,0,0,0,2] [] [] t11649 = true := by
  decide +kernel
def t11648 : CertTree := (.conflictDup 0 2 4 6)
theorem t11648_ok : checkTreeNode 11 72 7 [1,6,5,0,4,3,0,0,0,2] [] [] t11648 = true := by
  decide +kernel
def t11647 : CertTree := (.dual 10000 [(714,p 0x1555528e614728f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t11647_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,0,0,2] [6] [] t11647 = true := by
  decide +kernel
def t11646 : CertTree := (.advance 4 6 t28099)
theorem t11646_ok : checkTreeNode 11 72 7 [1,5,0,0,4,3,0,0,0,2] [] [] t11646 = true := by
  dsimp only [t11646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28099_ok]
  decide +kernel
def t11645 : CertTree := (.advance 8 10 t28098)
theorem t11645_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,6,5,2] [] [] t11645 = true := by
  dsimp only [t11645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28098_ok]
  decide +kernel
def t11644 : CertTree := (.advance 8 10 t28097)
theorem t11644_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,6,0,5,2] [] [] t11644 = true := by
  dsimp only [t11644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28097_ok]
  decide +kernel
def t11643 : CertTree := (.advance 8 10 t28096)
theorem t11643_ok : checkTreeNode 11 72 7 [1,0,0,4,6,3,0,0,5,2] [] [] t11643 = true := by
  dsimp only [t11643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28096_ok]
  decide +kernel
def t11642 : CertTree := (.advance 8 10 t28095)
theorem t11642_ok : checkTreeNode 11 72 7 [1,0,6,4,0,3,0,0,5,2] [] [] t11642 = true := by
  dsimp only [t11642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28095_ok]
  decide +kernel
def t11641 : CertTree := (.conflictDup 0 2 8 10)
theorem t11641_ok : checkTreeNode 11 72 7 [1,6,0,4,0,3,0,0,5,2] [] [] t11641 = true := by
  decide +kernel
def t11640 : CertTree := (.dual 10002 [(625,p 0xaaa49cc3c72906922082),(417,p 0xaaa41cc3c62905922082),(208,p 0xaa239cc3462904922082),(417,p 0xa9e39cc34629048a1082),(833,p 0xa1082)] [])
theorem t11640_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,0,5,2] [6] [] t11640 = true := by
  decide +kernel
def t3684 : CertTree := (.branch false t11647 [(1,t11648),(3,t11649),(6,t11650),(7,t11651),(8,t11652)])
theorem t3684_ok : checkTreeNode 11 72 6 [1,0,5,0,4,3,0,0,0,2] [] [] t3684 = true := by
  dsimp only [t3684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11647_ok,t11648_ok,t11649_ok,t11650_ok,t11651_ok,t11652_ok]
  decide +kernel
def t3683 : CertTree := (.advance 0 2 t11646)
theorem t3683_ok : checkTreeNode 11 72 6 [1,5,0,0,4,3,0,0,0,2] [] [] t3683 = true := by
  dsimp only [t3683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11646_ok]
  decide +kernel
def t3682 : CertTree := (.dual 10005 [(556,p 0x2aaaa51cc28e51e69a3082),(555,p 0x2aa9e39cc1ce51a38e1882),(556,p 0x1554f1ce61638e1882)] [])
theorem t3682_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,0,0,2] [5] [] t3682 = true := by
  decide +kernel
def t3681 : CertTree := (.branch false t11640 [(1,t11641),(2,t11642),(4,t11643),(6,t11644),(7,t11645)])
theorem t3681_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,0,5,2] [] [] t3681 = true := by
  dsimp only [t3681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11640_ok,t11641_ok,t11642_ok,t11643_ok,t11644_ok,t11645_ok]
  decide +kernel
end Pure11L72
