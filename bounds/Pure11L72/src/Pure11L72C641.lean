import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230333 : CertTree := (.conflictDup 1 4 6 10)
theorem t230333_ok : checkTreeNode 11 72 19 [1,2,18,6,8,9,10,5,7,4] [13] [] t230333 = true := by
  decide +kernel
def t230332 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230332_ok : checkTreeNode 11 72 19 [1,2,0,6,8,9,10,5,7,4] [18,13] [] t230332 = true := by
  decide +kernel
def t229843 : CertTree := (.branch false t230332 [(2,t230333)])
theorem t229843_ok : checkTreeNode 11 72 18 [1,2,0,6,8,9,10,5,7,4] [13] [] t229843 = true := by
  dsimp only [t229843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230332_ok,t230333_ok]
  decide +kernel
def t228488 : CertTree := (.advance 4 6 t229843)
theorem t228488_ok : checkTreeNode 11 72 17 [1,2,0,6,8,9,10,5,7,4] [13] [] t228488 = true := by
  dsimp only [t228488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229843_ok]
  decide +kernel
def t225879 : CertTree := (.advance 7 10 t228488)
theorem t225879_ok : checkTreeNode 11 72 16 [1,2,0,6,8,9,10,5,7,4] [13] [] t225879 = true := by
  dsimp only [t225879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228488_ok]
  decide +kernel
def t225878 : CertTree := (.conflictDup 1 3 7 10)
theorem t225878_ok : checkTreeNode 11 72 16 [1,2,15,8,11,9,5,7,6,4] [] [] t225878 = true := by
  decide +kernel
def t225877 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225877_ok : checkTreeNode 11 72 16 [1,2,0,8,11,9,5,7,6,4] [15] [] t225877 = true := by
  decide +kernel
def t225876 : CertTree := (.conflictDup 3 5 7 9)
theorem t225876_ok : checkTreeNode 11 72 16 [1,2,9,7,14,8,5,15,6,4] [] [] t225876 = true := by
  decide +kernel
def t225875 : CertTree := (.dual 1 [] [])
theorem t225875_ok : checkTreeNode 11 72 16 [1,2,9,7,14,8,5,0,6,4] [15] [] t225875 = true := by
  decide +kernel
def t220471 : CertTree := (.conflictDup 1 3 7 10)
theorem t220471_ok : checkTreeNode 11 72 15 [1,2,14,6,9,10,8,5,7,4] [] [] t220471 = true := by
  decide +kernel
def t220470 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t220470_ok : checkTreeNode 11 72 15 [1,2,0,6,9,10,8,5,7,4] [14] [] t220470 = true := by
  decide +kernel
def t220469 : CertTree := (.advance 6 8 t225879)
theorem t220469_ok : checkTreeNode 11 72 15 [1,2,0,6,8,9,10,5,7,4] [13] [] t220469 = true := by
  dsimp only [t220469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225879_ok]
  decide +kernel
def t220468 : CertTree := (.branch false t225877 [(2,t225878)])
theorem t220468_ok : checkTreeNode 11 72 15 [1,2,0,8,11,9,5,7,6,4] [] [] t220468 = true := by
  dsimp only [t220468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225877_ok,t225878_ok]
  decide +kernel
def t220467 : CertTree := (.conflictDup 2 4 6 9)
theorem t220467_ok : checkTreeNode 11 72 15 [1,2,14,9,7,8,5,12,6,4] [11] [] t220467 = true := by
  decide +kernel
def t220466 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220466_ok : checkTreeNode 11 72 15 [1,2,0,9,7,8,5,12,6,4] [14,11] [] t220466 = true := by
  decide +kernel
def t220465 : CertTree := (.conflictDup 0 4 6 8)
theorem t220465_ok : checkTreeNode 11 72 15 [1,2,9,7,0,8,5,14,6,4] [] [] t220465 = true := by
  decide +kernel
def t220464 : CertTree := (.branch false t225875 [(7,t225876)])
theorem t220464_ok : checkTreeNode 11 72 15 [1,2,9,7,14,8,5,0,6,4] [] [] t220464 = true := by
  dsimp only [t220464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225875_ok,t225876_ok]
  decide +kernel
def t220463 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t220463_ok : checkTreeNode 11 72 15 [1,2,9,7,0,8,5,0,6,4] [14] [] t220463 = true := by
  decide +kernel
def t208002 : CertTree := (.branch false t220470 [(2,t220471)])
theorem t208002_ok : checkTreeNode 11 72 14 [1,2,0,6,9,10,8,5,7,4] [] [] t208002 = true := by
  dsimp only [t208002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220470_ok,t220471_ok]
  decide +kernel
def t208001 : CertTree := (.conflictDup 0 3 7 10)
theorem t208001_ok : checkTreeNode 11 72 14 [1,2,13,6,8,9,10,5,7,4] [] [] t208001 = true := by
  decide +kernel
def t208000 : CertTree := (.advance 3 5 t220469)
theorem t208000_ok : checkTreeNode 11 72 14 [1,2,0,6,8,9,10,5,7,4] [13] [] t208000 = true := by
  dsimp only [t208000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220469_ok]
  decide +kernel
def t207999 : CertTree := (.conflictDup 2 4 7 10)
theorem t207999_ok : checkTreeNode 11 72 14 [1,2,6,13,7,11,12,5,10,4] [] [] t207999 = true := by
  decide +kernel
def t207998 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207998_ok : checkTreeNode 11 72 14 [1,2,6,0,7,11,12,5,10,4] [13] [] t207998 = true := by
  decide +kernel
def t207997 : CertTree := (.advance 5 7 t220468)
theorem t207997_ok : checkTreeNode 11 72 14 [1,2,0,8,11,9,5,7,6,4] [] [] t207997 = true := by
  dsimp only [t207997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220468_ok]
  decide +kernel
def t207996 : CertTree := (.conflictDup 3 6 6 9)
theorem t207996_ok : checkTreeNode 11 72 14 [1,2,0,9,8,7,5,13,6,4] [11] [] t207996 = true := by
  decide +kernel
def t207995 : CertTree := (.conflictDup 1 3 4 6)
theorem t207995_ok : checkTreeNode 11 72 14 [1,2,13,9,8,7,5,0,6,4] [11] [] t207995 = true := by
  decide +kernel
def t207994 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207994_ok : checkTreeNode 11 72 14 [1,2,0,9,8,7,5,0,6,4] [13,11] [] t207994 = true := by
  decide +kernel
def t207993 : CertTree := (.conflictDup 3 6 6 9)
theorem t207993_ok : checkTreeNode 11 72 14 [1,2,0,8,9,7,5,13,6,4] [11] [] t207993 = true := by
  decide +kernel
def t207992 : CertTree := (.conflictDup 2 4 4 7)
theorem t207992_ok : checkTreeNode 11 72 14 [1,2,13,8,9,7,5,0,6,4] [11] [] t207992 = true := by
  decide +kernel
def t207991 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207991_ok : checkTreeNode 11 72 14 [1,2,0,8,9,7,5,0,6,4] [13,11] [] t207991 = true := by
  decide +kernel
def t207990 : CertTree := (.branch false t220466 [(2,t220467)])
theorem t207990_ok : checkTreeNode 11 72 14 [1,2,0,9,7,8,5,12,6,4] [11] [] t207990 = true := by
  dsimp only [t207990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220466_ok,t220467_ok]
  decide +kernel
def t207989 : CertTree := (.conflictDup 1 4 6 9)
theorem t207989_ok : checkTreeNode 11 72 14 [1,2,13,8,7,9,5,12,6,4] [11] [] t207989 = true := by
  decide +kernel
def t207988 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207988_ok : checkTreeNode 11 72 14 [1,2,0,8,7,9,5,12,6,4] [13,11] [] t207988 = true := by
  decide +kernel
def t207987 : CertTree := (.conflictDup 1 4 7 9)
theorem t207987_ok : checkTreeNode 11 72 14 [1,2,9,8,7,0,5,13,6,4] [] [] t207987 = true := by
  decide +kernel
def t207986 : CertTree := (.conflictDup 0 4 4 6)
theorem t207986_ok : checkTreeNode 11 72 14 [1,2,9,8,7,13,5,0,6,4] [] [] t207986 = true := by
  decide +kernel
def t207985 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207985_ok : checkTreeNode 11 72 14 [1,2,9,8,7,0,5,0,6,4] [13] [] t207985 = true := by
  decide +kernel
def t207984 : CertTree := (.branch false t220463 [(4,t220464),(7,t220465)])
theorem t207984_ok : checkTreeNode 11 72 14 [1,2,9,7,0,8,5,0,6,4] [] [] t207984 = true := by
  dsimp only [t207984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220463_ok,t220464_ok,t220465_ok]
  decide +kernel
def t207983 : CertTree := (.conflictDup 0 4 7 9)
theorem t207983_ok : checkTreeNode 11 72 14 [1,2,9,7,8,0,5,13,6,4] [] [] t207983 = true := by
  decide +kernel
def t207982 : CertTree := (.conflictDup 1 4 5 7)
theorem t207982_ok : checkTreeNode 11 72 14 [1,2,9,7,8,13,5,0,6,4] [] [] t207982 = true := by
  decide +kernel
def t207981 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207981_ok : checkTreeNode 11 72 14 [1,2,9,7,8,0,5,0,6,4] [13] [] t207981 = true := by
  decide +kernel
def t184286 : CertTree := (.advance 6 8 t208002)
theorem t184286_ok : checkTreeNode 11 72 13 [1,2,0,6,9,10,8,5,7,4] [] [] t184286 = true := by
  dsimp only [t184286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208002_ok]
  decide +kernel
def t184285 : CertTree := (.branch false t208000 [(2,t208001)])
theorem t184285_ok : checkTreeNode 11 72 13 [1,2,0,6,8,9,10,5,7,4] [] [] t184285 = true := by
  dsimp only [t184285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208000_ok,t208001_ok]
  decide +kernel
def t184284 : CertTree := (.conflictDup 4 6 7 10)
theorem t184284_ok : checkTreeNode 11 72 13 [1,2,6,0,12,7,11,5,10,4] [] [] t184284 = true := by
  decide +kernel
def t184283 : CertTree := (.conflictDup 2 4 5 7)
theorem t184283_ok : checkTreeNode 11 72 13 [1,2,6,12,0,7,11,5,10,4] [] [] t184283 = true := by
  decide +kernel
def t184282 : CertTree := (.dual 1 [] [])
theorem t184282_ok : checkTreeNode 11 72 13 [1,2,6,0,0,7,11,5,10,4] [12] [] t184282 = true := by
  decide +kernel
def t184281 : CertTree := (.conflictDup 5 7 7 10)
theorem t184281_ok : checkTreeNode 11 72 13 [1,2,6,0,11,7,12,5,10,4] [] [] t184281 = true := by
  decide +kernel
def t184280 : CertTree := (.conflictDup 2 4 4 6)
theorem t184280_ok : checkTreeNode 11 72 13 [1,2,6,12,11,7,0,5,10,4] [] [] t184280 = true := by
  decide +kernel
def t184279 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t184279_ok : checkTreeNode 11 72 13 [1,2,6,0,11,7,0,5,10,4] [12] [] t184279 = true := by
  decide +kernel
def t184278 : CertTree := (.conflictDup 5 7 7 9)
theorem t184278_ok : checkTreeNode 11 72 13 [1,2,6,0,11,7,10,5,12,4] [] [] t184278 = true := by
  decide +kernel
def t184277 : CertTree := (.conflictDup 2 4 4 6)
theorem t184277_ok : checkTreeNode 11 72 13 [1,2,6,12,11,7,10,5,0,4] [] [] t184277 = true := by
  decide +kernel
def t184276 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184276_ok : checkTreeNode 11 72 13 [1,2,6,0,11,7,10,5,0,4] [12] [] t184276 = true := by
  decide +kernel
def t184275 : CertTree := (.conflictDup 4 6 6 8)
theorem t184275_ok : checkTreeNode 11 72 13 [1,2,6,0,10,7,12,5,11,4] [] [] t184275 = true := by
  decide +kernel
def t184274 : CertTree := (.conflictDup 1 4 7 10)
theorem t184274_ok : checkTreeNode 11 72 13 [1,2,6,12,10,7,0,5,11,4] [] [] t184274 = true := by
  decide +kernel
def t184273 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t184273_ok : checkTreeNode 11 72 13 [1,2,6,0,10,7,0,5,11,4] [12] [] t184273 = true := by
  decide +kernel
def t184272 : CertTree := (.conflictDup 6 8 8 10)
theorem t184272_ok : checkTreeNode 11 72 13 [1,2,6,0,10,7,11,5,12,4] [] [] t184272 = true := by
  decide +kernel
def t184271 : CertTree := (.conflictDup 2 4 5 7)
theorem t184271_ok : checkTreeNode 11 72 13 [1,2,6,12,10,7,11,5,0,4] [] [] t184271 = true := by
  decide +kernel
def t184270 : CertTree := (.dual 1 [] [])
theorem t184270_ok : checkTreeNode 11 72 13 [1,2,6,0,10,7,11,5,0,4] [12] [] t184270 = true := by
  decide +kernel
def t184269 : CertTree := (.conflictDup 4 6 7 10)
theorem t184269_ok : checkTreeNode 11 72 13 [1,2,6,0,7,12,11,5,10,4] [] [] t184269 = true := by
  decide +kernel
def t184268 : CertTree := (.conflictDup 3 5 7 10)
theorem t184268_ok : checkTreeNode 11 72 13 [1,2,6,12,7,0,11,5,10,4] [] [] t184268 = true := by
  decide +kernel
def t184267 : CertTree := (.dual 1 [] [])
theorem t184267_ok : checkTreeNode 11 72 13 [1,2,6,0,7,0,11,5,10,4] [12] [] t184267 = true := by
  decide +kernel
def t184266 : CertTree := (.branch false t207998 [(3,t207999)])
theorem t184266_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,12,5,10,4] [] [] t184266 = true := by
  dsimp only [t184266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207998_ok,t207999_ok]
  decide +kernel
def t184265 : CertTree := (.conflictDup 3 5 7 10)
theorem t184265_ok : checkTreeNode 11 72 13 [1,2,6,12,7,11,0,5,10,4] [] [] t184265 = true := by
  decide +kernel
def t184264 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t184264_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,0,5,10,4] [12] [] t184264 = true := by
  decide +kernel
def t184263 : CertTree := (.conflictDup 5 7 7 10)
theorem t184263_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,10,5,12,4] [] [] t184263 = true := by
  decide +kernel
def t184262 : CertTree := (.conflictDup 0 4 5 7)
theorem t184262_ok : checkTreeNode 11 72 13 [1,2,6,12,7,11,10,5,0,4] [] [] t184262 = true := by
  decide +kernel
def t184261 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184261_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,10,5,0,4] [12] [] t184261 = true := by
  decide +kernel
def t184260 : CertTree := (.conflictDup 2 4 7 9)
theorem t184260_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,10,5,12,4] [] [] t184260 = true := by
  decide +kernel
def t184259 : CertTree := (.conflictDup 0 5 5 8)
theorem t184259_ok : checkTreeNode 11 72 13 [1,2,6,11,7,12,10,5,0,4] [] [] t184259 = true := by
  decide +kernel
def t184258 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t184258_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,10,5,0,4] [12] [] t184258 = true := by
  decide +kernel
def t184257 : CertTree := (.conflictDup 4 6 6 8)
theorem t184257_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,12,5,11,4] [] [] t184257 = true := by
  decide +kernel
def t184256 : CertTree := (.conflictDup 1 4 7 10)
theorem t184256_ok : checkTreeNode 11 72 13 [1,2,6,12,7,10,0,5,11,4] [] [] t184256 = true := by
  decide +kernel
def t184255 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t184255_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,0,5,11,4] [12] [] t184255 = true := by
  decide +kernel
def t184254 : CertTree := (.conflictDup 6 8 8 10)
theorem t184254_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,11,5,12,4] [] [] t184254 = true := by
  decide +kernel
def t184253 : CertTree := (.conflictDup 0 4 5 7)
theorem t184253_ok : checkTreeNode 11 72 13 [1,2,6,12,7,10,11,5,0,4] [] [] t184253 = true := by
  decide +kernel
def t184252 : CertTree := (.dual 1 [] [])
theorem t184252_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,11,5,0,4] [12] [] t184252 = true := by
  decide +kernel
def t184251 : CertTree := (.advance 7 9 t207997)
theorem t184251_ok : checkTreeNode 11 72 13 [1,2,0,8,11,9,5,7,6,4] [] [] t184251 = true := by
  dsimp only [t184251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207997_ok]
  decide +kernel
def t184250 : CertTree := (.branch false t207994 [(2,t207995),(7,t207996)])
theorem t184250_ok : checkTreeNode 11 72 13 [1,2,0,9,8,7,5,0,6,4] [11] [] t184250 = true := by
  dsimp only [t184250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207994_ok,t207995_ok,t207996_ok]
  decide +kernel
def t184249 : CertTree := (.branch false t207991 [(2,t207992),(7,t207993)])
theorem t184249_ok : checkTreeNode 11 72 13 [1,2,0,8,9,7,5,0,6,4] [11] [] t184249 = true := by
  dsimp only [t184249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207991_ok,t207992_ok,t207993_ok]
  decide +kernel
def t184248 : CertTree := (.advance 5 7 t207990)
theorem t184248_ok : checkTreeNode 11 72 13 [1,2,0,9,7,8,5,12,6,4] [11] [] t184248 = true := by
  dsimp only [t184248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207990_ok]
  decide +kernel
def t184247 : CertTree := (.conflictDup 0 3 4 6)
theorem t184247_ok : checkTreeNode 11 72 13 [1,2,12,9,7,8,5,0,6,4] [11] [] t184247 = true := by
  decide +kernel
def t184246 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184246_ok : checkTreeNode 11 72 13 [1,2,0,9,7,8,5,0,6,4] [12,11] [] t184246 = true := by
  decide +kernel
def t184245 : CertTree := (.branch false t207988 [(2,t207989)])
theorem t184245_ok : checkTreeNode 11 72 13 [1,2,0,8,7,9,5,12,6,4] [11] [] t184245 = true := by
  dsimp only [t184245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207988_ok,t207989_ok]
  decide +kernel
def t184244 : CertTree := (.conflictDup 1 3 5 7)
theorem t184244_ok : checkTreeNode 11 72 13 [1,2,12,8,7,9,5,0,6,4] [11] [] t184244 = true := by
  decide +kernel
def t184243 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184243_ok : checkTreeNode 11 72 13 [1,2,0,8,7,9,5,0,6,4] [12,11] [] t184243 = true := by
  decide +kernel
def t184242 : CertTree := (.branch false t207985 [(5,t207986),(7,t207987)])
theorem t184242_ok : checkTreeNode 11 72 13 [1,2,9,8,7,0,5,0,6,4] [] [] t184242 = true := by
  dsimp only [t184242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207985_ok,t207986_ok,t207987_ok]
  decide +kernel
def t184241 : CertTree := (.conflictDup 4 6 7 9)
theorem t184241_ok : checkTreeNode 11 72 13 [1,2,0,8,7,11,5,12,6,4] [9] [] t184241 = true := by
  decide +kernel
def t184240 : CertTree := (.conflictDup 0 4 4 7)
theorem t184240_ok : checkTreeNode 11 72 13 [1,2,12,8,7,11,5,0,6,4] [9] [] t184240 = true := by
  decide +kernel
def t184239 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184239_ok : checkTreeNode 11 72 13 [1,2,0,8,7,11,5,0,6,4] [12,9] [] t184239 = true := by
  decide +kernel
def t184238 : CertTree := (.conflictDup 4 7 7 10)
theorem t184238_ok : checkTreeNode 11 72 13 [1,2,0,7,9,8,5,12,6,4] [11] [] t184238 = true := by
  decide +kernel
def t184237 : CertTree := (.conflictDup 0 4 4 7)
theorem t184237_ok : checkTreeNode 11 72 13 [1,2,12,7,9,8,5,0,6,4] [11] [] t184237 = true := by
  decide +kernel
def t184236 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184236_ok : checkTreeNode 11 72 13 [1,2,0,7,9,8,5,0,6,4] [12,11] [] t184236 = true := by
  decide +kernel
def t184235 : CertTree := (.advance 5 7 t207984)
theorem t184235_ok : checkTreeNode 11 72 13 [1,2,9,7,0,8,5,0,6,4] [] [] t184235 = true := by
  dsimp only [t184235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207984_ok]
  decide +kernel
def t184234 : CertTree := (.conflictDup 4 7 7 10)
theorem t184234_ok : checkTreeNode 11 72 13 [1,2,0,7,8,9,5,12,6,4] [11] [] t184234 = true := by
  decide +kernel
def t184233 : CertTree := (.conflictDup 1 3 5 7)
theorem t184233_ok : checkTreeNode 11 72 13 [1,2,12,7,8,9,5,0,6,4] [11] [] t184233 = true := by
  decide +kernel
def t184232 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184232_ok : checkTreeNode 11 72 13 [1,2,0,7,8,9,5,0,6,4] [12,11] [] t184232 = true := by
  decide +kernel
def t184231 : CertTree := (.branch false t207981 [(5,t207982),(7,t207983)])
theorem t184231_ok : checkTreeNode 11 72 13 [1,2,9,7,8,0,5,0,6,4] [] [] t184231 = true := by
  dsimp only [t184231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207981_ok,t207982_ok,t207983_ok]
  decide +kernel
def t152235 : CertTree := (.advance 7 9 t184286)
theorem t152235_ok : checkTreeNode 11 72 12 [1,2,0,6,9,10,8,5,7,4] [] [] t152235 = true := by
  dsimp only [t152235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184286_ok]
  decide +kernel
def t152234 : CertTree := (.advance 7 9 t184285)
theorem t152234_ok : checkTreeNode 11 72 12 [1,2,0,6,8,9,10,5,7,4] [] [] t152234 = true := by
  dsimp only [t152234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184285_ok]
  decide +kernel
def t152233 : CertTree := (.branch false t184282 [(3,t184283),(4,t184284)])
theorem t152233_ok : checkTreeNode 11 72 12 [1,2,6,0,0,7,11,5,10,4] [] [] t152233 = true := by
  dsimp only [t152233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184282_ok,t184283_ok,t184284_ok]
  decide +kernel
def t152232 : CertTree := (.branch false t184279 [(3,t184280),(6,t184281)])
theorem t152232_ok : checkTreeNode 11 72 12 [1,2,6,0,11,7,0,5,10,4] [] [] t152232 = true := by
  dsimp only [t152232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184279_ok,t184280_ok,t184281_ok]
  decide +kernel
def t152231 : CertTree := (.conflictDup 1 4 7 10)
theorem t152231_ok : checkTreeNode 11 72 12 [1,2,6,11,0,7,0,5,10,4] [] [] t152231 = true := by
  decide +kernel
def t152230 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t152230_ok : checkTreeNode 11 72 12 [1,2,6,0,0,7,0,5,10,4] [11] [] t152230 = true := by
  decide +kernel
def t152229 : CertTree := (.conflictDup 6 8 8 10)
theorem t152229_ok : checkTreeNode 11 72 12 [1,2,6,0,0,7,10,5,11,4] [] [] t152229 = true := by
  decide +kernel
def t152228 : CertTree := (.branch false t184276 [(3,t184277),(8,t184278)])
theorem t152228_ok : checkTreeNode 11 72 12 [1,2,6,0,11,7,10,5,0,4] [] [] t152228 = true := by
  dsimp only [t152228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184276_ok,t184277_ok,t184278_ok]
  decide +kernel
def t152227 : CertTree := (.conflictDup 2 4 5 7)
theorem t152227_ok : checkTreeNode 11 72 12 [1,2,6,11,0,7,10,5,0,4] [] [] t152227 = true := by
  decide +kernel
def t152226 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152226_ok : checkTreeNode 11 72 12 [1,2,6,0,0,7,10,5,0,4] [11] [] t152226 = true := by
  decide +kernel
def t152225 : CertTree := (.branch false t184273 [(3,t184274),(6,t184275)])
theorem t152225_ok : checkTreeNode 11 72 12 [1,2,6,0,10,7,0,5,11,4] [] [] t152225 = true := by
  dsimp only [t152225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184273_ok,t184274_ok,t184275_ok]
  decide +kernel
def t152224 : CertTree := (.branch false t184270 [(3,t184271),(8,t184272)])
theorem t152224_ok : checkTreeNode 11 72 12 [1,2,6,0,10,7,11,5,0,4] [] [] t152224 = true := by
  dsimp only [t152224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184270_ok,t184271_ok,t184272_ok]
  decide +kernel
def t152223 : CertTree := (.conflictDup 2 4 4 6)
theorem t152223_ok : checkTreeNode 11 72 12 [1,2,6,11,10,7,0,5,0,4] [] [] t152223 = true := by
  decide +kernel
def t152222 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152222_ok : checkTreeNode 11 72 12 [1,2,6,0,10,7,0,5,0,4] [11] [] t152222 = true := by
  decide +kernel
def t152221 : CertTree := (.conflictDup 2 4 7 9)
theorem t152221_ok : checkTreeNode 11 72 12 [1,2,6,10,0,7,0,5,11,4] [] [] t152221 = true := by
  decide +kernel
def t152220 : CertTree := (.conflictDup 2 4 6 8)
theorem t152220_ok : checkTreeNode 11 72 12 [1,2,6,10,0,7,11,5,0,4] [] [] t152220 = true := by
  decide +kernel
def t152219 : CertTree := (.conflictDup 1 4 4 6)
theorem t152219_ok : checkTreeNode 11 72 12 [1,2,6,10,11,7,0,5,0,4] [] [] t152219 = true := by
  decide +kernel
def t152218 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t152218_ok : checkTreeNode 11 72 12 [1,2,6,10,0,7,0,5,0,4] [11] [] t152218 = true := by
  decide +kernel
def t152217 : CertTree := (.branch false t184267 [(3,t184268),(5,t184269)])
theorem t152217_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,11,5,10,4] [] [] t152217 = true := by
  dsimp only [t152217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184267_ok,t184268_ok,t184269_ok]
  decide +kernel
def t152216 : CertTree := (.branch false t184264 [(3,t184265),(6,t184266)])
theorem t152216_ok : checkTreeNode 11 72 12 [1,2,6,0,7,11,0,5,10,4] [] [] t152216 = true := by
  dsimp only [t152216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184264_ok,t184265_ok,t184266_ok]
  decide +kernel
def t152215 : CertTree := (.conflictDup 1 4 7 10)
theorem t152215_ok : checkTreeNode 11 72 12 [1,2,6,11,7,0,0,5,10,4] [] [] t152215 = true := by
  decide +kernel
def t152214 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t152214_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,0,5,10,4] [11] [] t152214 = true := by
  decide +kernel
def t152213 : CertTree := (.conflictDup 6 8 8 10)
theorem t152213_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,10,5,11,4] [] [] t152213 = true := by
  decide +kernel
def t152212 : CertTree := (.branch false t184261 [(3,t184262),(8,t184263)])
theorem t152212_ok : checkTreeNode 11 72 12 [1,2,6,0,7,11,10,5,0,4] [] [] t152212 = true := by
  dsimp only [t152212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184261_ok,t184262_ok,t184263_ok]
  decide +kernel
def t152211 : CertTree := (.branch false t184258 [(5,t184259),(8,t184260)])
theorem t152211_ok : checkTreeNode 11 72 12 [1,2,6,11,7,0,10,5,0,4] [] [] t152211 = true := by
  dsimp only [t152211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184258_ok,t184259_ok,t184260_ok]
  decide +kernel
def t152210 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152210_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,10,5,0,4] [11] [] t152210 = true := by
  decide +kernel
def t152209 : CertTree := (.branch false t184255 [(3,t184256),(6,t184257)])
theorem t152209_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,0,5,11,4] [] [] t152209 = true := by
  dsimp only [t152209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184255_ok,t184256_ok,t184257_ok]
  decide +kernel
def t152208 : CertTree := (.branch false t184252 [(3,t184253),(8,t184254)])
theorem t152208_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,11,5,0,4] [] [] t152208 = true := by
  dsimp only [t152208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184252_ok,t184253_ok,t184254_ok]
  decide +kernel
def t152207 : CertTree := (.conflictDup 2 4 4 6)
theorem t152207_ok : checkTreeNode 11 72 12 [1,2,6,11,7,10,0,5,0,4] [] [] t152207 = true := by
  decide +kernel
def t152206 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152206_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,0,5,0,4] [11] [] t152206 = true := by
  decide +kernel
def t152205 : CertTree := (.advance 6 8 t184251)
theorem t152205_ok : checkTreeNode 11 72 12 [1,2,0,8,11,9,5,7,6,4] [] [] t152205 = true := by
  dsimp only [t152205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184251_ok]
  decide +kernel
def t152204 : CertTree := (.conflictDup 1 3 7 9)
theorem t152204_ok : checkTreeNode 11 72 12 [1,2,11,8,0,9,5,7,6,4] [] [] t152204 = true := by
  decide +kernel
def t152203 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t152203_ok : checkTreeNode 11 72 12 [1,2,0,8,0,9,5,7,6,4] [11] [] t152203 = true := by
  decide +kernel
def t152202 : CertTree := (.conflictDup 3 5 5 8)
theorem t152202_ok : checkTreeNode 11 72 12 [1,2,0,11,9,7,5,8,6,4] [] [] t152202 = true := by
  decide +kernel
def t152201 : CertTree := (.conflictDup 0 3 7 9)
theorem t152201_ok : checkTreeNode 11 72 12 [1,2,11,0,9,7,5,8,6,4] [] [] t152201 = true := by
  decide +kernel
def t152200 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t152200_ok : checkTreeNode 11 72 12 [1,2,0,0,9,7,5,8,6,4] [11] [] t152200 = true := by
  decide +kernel
def t152199 : CertTree := (.conflictDup 4 6 7 10)
theorem t152199_ok : checkTreeNode 11 72 12 [1,2,0,9,11,7,5,8,6,4] [] [] t152199 = true := by
  decide +kernel
def t152198 : CertTree := (.conflictDup 0 3 7 9)
theorem t152198_ok : checkTreeNode 11 72 12 [1,2,11,9,0,7,5,8,6,4] [] [] t152198 = true := by
  decide +kernel
def t152197 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t152197_ok : checkTreeNode 11 72 12 [1,2,0,9,0,7,5,8,6,4] [11] [] t152197 = true := by
  decide +kernel
def t152196 : CertTree := (.conflictDup 3 5 7 9)
theorem t152196_ok : checkTreeNode 11 72 12 [1,2,0,9,8,7,5,11,6,4] [] [] t152196 = true := by
  decide +kernel
def t152195 : CertTree := (.conflictDup 2 4 4 7)
theorem t152195_ok : checkTreeNode 11 72 12 [1,2,11,9,8,7,5,0,6,4] [] [] t152195 = true := by
  decide +kernel
def t152194 : CertTree := (.advance 5 7 t184250)
theorem t152194_ok : checkTreeNode 11 72 12 [1,2,0,9,8,7,5,0,6,4] [11] [] t152194 = true := by
  dsimp only [t152194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184250_ok]
  decide +kernel
def t152193 : CertTree := (.conflictDup 3 5 7 10)
theorem t152193_ok : checkTreeNode 11 72 12 [1,2,0,8,11,7,5,9,6,4] [] [] t152193 = true := by
  decide +kernel
def t152192 : CertTree := (.conflictDup 2 4 7 10)
theorem t152192_ok : checkTreeNode 11 72 12 [1,2,11,8,0,7,5,9,6,4] [] [] t152192 = true := by
  decide +kernel
def t152191 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t152191_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,5,9,6,4] [11] [] t152191 = true := by
  decide +kernel
def t152190 : CertTree := (.conflictDup 4 7 7 10)
theorem t152190_ok : checkTreeNode 11 72 12 [1,2,0,8,9,7,5,11,6,4] [] [] t152190 = true := by
  decide +kernel
def t152189 : CertTree := (.conflictDup 1 4 4 7)
theorem t152189_ok : checkTreeNode 11 72 12 [1,2,11,8,9,7,5,0,6,4] [] [] t152189 = true := by
  decide +kernel
def t152188 : CertTree := (.advance 5 7 t184249)
theorem t152188_ok : checkTreeNode 11 72 12 [1,2,0,8,9,7,5,0,6,4] [11] [] t152188 = true := by
  dsimp only [t152188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184249_ok]
  decide +kernel
def t152187 : CertTree := (.conflictDup 4 6 7 10)
theorem t152187_ok : checkTreeNode 11 72 12 [1,2,0,9,7,11,5,8,6,4] [] [] t152187 = true := by
  decide +kernel
def t152186 : CertTree := (.conflictDup 0 3 7 9)
theorem t152186_ok : checkTreeNode 11 72 12 [1,2,11,9,7,0,5,8,6,4] [] [] t152186 = true := by
  decide +kernel
def t152185 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t152185_ok : checkTreeNode 11 72 12 [1,2,0,9,7,0,5,8,6,4] [11] [] t152185 = true := by
  decide +kernel
def t152184 : CertTree := (.conflictDup 3 5 6 8)
theorem t152184_ok : checkTreeNode 11 72 12 [1,2,0,9,7,8,5,11,6,4] [] [] t152184 = true := by
  decide +kernel
def t152183 : CertTree := (.conflictDup 1 3 5 7)
theorem t152183_ok : checkTreeNode 11 72 12 [1,2,11,9,7,8,5,0,6,4] [] [] t152183 = true := by
  decide +kernel
def t152182 : CertTree := (.branch false t184246 [(2,t184247),(7,t184248)])
theorem t152182_ok : checkTreeNode 11 72 12 [1,2,0,9,7,8,5,0,6,4] [11] [] t152182 = true := by
  dsimp only [t152182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184246_ok,t184247_ok,t184248_ok]
  decide +kernel
def t152181 : CertTree := (.conflictDup 4 7 7 10)
theorem t152181_ok : checkTreeNode 11 72 12 [1,2,0,8,7,9,5,11,6,4] [] [] t152181 = true := by
  decide +kernel
def t152180 : CertTree := (.conflictDup 0 3 5 7)
theorem t152180_ok : checkTreeNode 11 72 12 [1,2,11,8,7,9,5,0,6,4] [] [] t152180 = true := by
  decide +kernel
def t152179 : CertTree := (.branch false t184243 [(2,t184244),(7,t184245)])
theorem t152179_ok : checkTreeNode 11 72 12 [1,2,0,8,7,9,5,0,6,4] [11] [] t152179 = true := by
  dsimp only [t152179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184243_ok,t184244_ok,t184245_ok]
  decide +kernel
def t152178 : CertTree := (.advance 0 3 t184242)
theorem t152178_ok : checkTreeNode 11 72 12 [1,2,9,8,7,0,5,0,6,4] [] [] t152178 = true := by
  dsimp only [t152178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184242_ok]
  decide +kernel
def t152177 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t152177_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,5,11,6,4] [9] [] t152177 = true := by
  decide +kernel
def t152176 : CertTree := (.branch false t184239 [(2,t184240),(7,t184241)])
theorem t152176_ok : checkTreeNode 11 72 12 [1,2,0,8,7,11,5,0,6,4] [9] [] t152176 = true := by
  dsimp only [t152176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184239_ok,t184240_ok,t184241_ok]
  decide +kernel
def t152175 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t152175_ok : checkTreeNode 11 72 12 [1,2,11,8,7,0,5,0,6,4] [9] [] t152175 = true := by
  decide +kernel
def t152174 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t152174_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,5,0,6,4] [11,9] [] t152174 = true := by
  decide +kernel
def t152173 : CertTree := (.conflictDup 3 5 5 7)
theorem t152173_ok : checkTreeNode 11 72 12 [1,2,0,7,9,11,5,8,6,4] [] [] t152173 = true := by
  decide +kernel
def t152172 : CertTree := (.conflictDup 2 4 7 10)
theorem t152172_ok : checkTreeNode 11 72 12 [1,2,11,7,9,0,5,8,6,4] [] [] t152172 = true := by
  decide +kernel
def t152171 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t152171_ok : checkTreeNode 11 72 12 [1,2,0,7,9,0,5,8,6,4] [11] [] t152171 = true := by
  decide +kernel
def t152170 : CertTree := (.conflictDup 4 6 7 10)
theorem t152170_ok : checkTreeNode 11 72 12 [1,2,0,7,11,8,5,9,6,4] [] [] t152170 = true := by
  decide +kernel
def t152169 : CertTree := (.conflictDup 1 4 6 9)
theorem t152169_ok : checkTreeNode 11 72 12 [1,2,11,7,0,8,5,9,6,4] [] [] t152169 = true := by
  decide +kernel
def t152168 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t152168_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,5,9,6,4] [11] [] t152168 = true := by
  decide +kernel
def t152167 : CertTree := (.conflictDup 4 6 7 9)
theorem t152167_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,5,11,6,4] [] [] t152167 = true := by
  decide +kernel
def t152166 : CertTree := (.conflictDup 1 3 5 7)
theorem t152166_ok : checkTreeNode 11 72 12 [1,2,11,7,9,8,5,0,6,4] [] [] t152166 = true := by
  decide +kernel
def t152165 : CertTree := (.branch false t184236 [(2,t184237),(7,t184238)])
theorem t152165_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,5,0,6,4] [11] [] t152165 = true := by
  dsimp only [t152165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184236_ok,t184237_ok,t184238_ok]
  decide +kernel
def t152164 : CertTree := (.advance 0 3 t184235)
theorem t152164_ok : checkTreeNode 11 72 12 [1,2,9,7,0,8,5,0,6,4] [] [] t152164 = true := by
  dsimp only [t152164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184235_ok]
  decide +kernel
def t152163 : CertTree := (.conflictDup 4 6 7 9)
theorem t152163_ok : checkTreeNode 11 72 12 [1,2,0,7,8,9,5,11,6,4] [] [] t152163 = true := by
  decide +kernel
def t152162 : CertTree := (.conflictDup 0 3 5 7)
theorem t152162_ok : checkTreeNode 11 72 12 [1,2,11,7,8,9,5,0,6,4] [] [] t152162 = true := by
  decide +kernel
def t152161 : CertTree := (.branch false t184232 [(2,t184233),(7,t184234)])
theorem t152161_ok : checkTreeNode 11 72 12 [1,2,0,7,8,9,5,0,6,4] [11] [] t152161 = true := by
  dsimp only [t152161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184232_ok,t184233_ok,t184234_ok]
  decide +kernel
def t152160 : CertTree := (.advance 0 3 t184231)
theorem t152160_ok : checkTreeNode 11 72 12 [1,2,9,7,8,0,5,0,6,4] [] [] t152160 = true := by
  dsimp only [t152160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184231_ok]
  decide +kernel
def t114157 : CertTree := (.conflictDup 3 5 7 10)
theorem t114157_ok : checkTreeNode 11 72 11 [1,2,0,6,10,9,8,5,7,4] [] [] t114157 = true := by
  decide +kernel
def t114156 : CertTree := (.conflictDup 2 4 7 10)
theorem t114156_ok : checkTreeNode 11 72 11 [1,2,10,6,0,9,8,5,7,4] [] [] t114156 = true := by
  decide +kernel
def t114155 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114155_ok : checkTreeNode 11 72 11 [1,2,0,6,0,9,8,5,7,4] [10] [] t114155 = true := by
  decide +kernel
def t114154 : CertTree := (.advance 8 10 t152235)
theorem t114154_ok : checkTreeNode 11 72 11 [1,2,0,6,9,10,8,5,7,4] [] [] t114154 = true := by
  dsimp only [t114154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152235_ok]
  decide +kernel
def t114153 : CertTree := (.conflictDup 2 4 7 10)
theorem t114153_ok : checkTreeNode 11 72 11 [1,2,10,6,9,0,8,5,7,4] [] [] t114153 = true := by
  decide +kernel
def t114152 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t114152_ok : checkTreeNode 11 72 11 [1,2,0,6,9,0,8,5,7,4] [10] [] t114152 = true := by
  decide +kernel
def t114151 : CertTree := (.conflictDup 3 5 7 10)
theorem t114151_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,9,5,7,4] [] [] t114151 = true := by
  decide +kernel
def t114150 : CertTree := (.conflictDup 2 4 7 10)
theorem t114150_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,9,5,7,4] [] [] t114150 = true := by
  decide +kernel
def t114149 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114149_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,9,5,7,4] [10] [] t114149 = true := by
  decide +kernel
def t114148 : CertTree := (.conflictDup 3 5 6 8)
theorem t114148_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,10,5,7,4] [] [] t114148 = true := by
  decide +kernel
def t114147 : CertTree := (.conflictDup 2 4 7 10)
theorem t114147_ok : checkTreeNode 11 72 11 [1,2,10,6,9,8,0,5,7,4] [] [] t114147 = true := by
  decide +kernel
def t114146 : CertTree := (.dual 10002 [(1667,p 0x2639cc24418820c2),(3333,p 0x39ce)] [])
theorem t114146_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,0,5,7,4] [10] [] t114146 = true := by
  decide +kernel
def t114145 : CertTree := (.advance 8 10 t152234)
theorem t114145_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,10,5,7,4] [] [] t114145 = true := by
  dsimp only [t114145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152234_ok]
  decide +kernel
def t114144 : CertTree := (.conflictDup 2 4 7 10)
theorem t114144_ok : checkTreeNode 11 72 11 [1,2,10,6,8,9,0,5,7,4] [] [] t114144 = true := by
  decide +kernel
def t114143 : CertTree := (.dual 10002 [(1667,p 0x2639cc24418820c2),(3333,p 0x39ce)] [])
theorem t114143_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,0,5,7,4] [10] [] t114143 = true := by
  decide +kernel
def t114142 : CertTree := (.conflictDup 4 6 7 10)
theorem t114142_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,7,5,9,4] [] [] t114142 = true := by
  decide +kernel
def t114141 : CertTree := (.conflictDup 0 3 8 10)
theorem t114141_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,7,5,9,4] [] [] t114141 = true := by
  decide +kernel
def t114140 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114140_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,7,5,9,4] [10] [] t114140 = true := by
  decide +kernel
def t114139 : CertTree := (.conflictDup 3 5 8 10)
theorem t114139_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,7,5,10,4] [] [] t114139 = true := by
  decide +kernel
def t114138 : CertTree := (.conflictDup 1 3 6 8)
theorem t114138_ok : checkTreeNode 11 72 11 [1,2,10,6,8,9,7,5,0,4] [] [] t114138 = true := by
  decide +kernel
def t114137 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114137_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,7,5,0,4] [10] [] t114137 = true := by
  decide +kernel
def t114136 : CertTree := (.conflictDup 4 6 7 10)
theorem t114136_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,9,5,8,4] [] [] t114136 = true := by
  decide +kernel
def t114135 : CertTree := (.conflictDup 1 3 8 10)
theorem t114135_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,9,5,8,4] [] [] t114135 = true := by
  decide +kernel
def t114134 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t114134_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,9,5,8,4] [10] [] t114134 = true := by
  decide +kernel
def t114133 : CertTree := (.conflictDup 5 7 7 10)
theorem t114133_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,10,5,8,4] [] [] t114133 = true := by
  decide +kernel
def t114132 : CertTree := (.conflictDup 1 3 8 10)
theorem t114132_ok : checkTreeNode 11 72 11 [1,2,10,6,9,7,0,5,8,4] [] [] t114132 = true := by
  decide +kernel
def t114131 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t114131_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,0,5,8,4] [10] [] t114131 = true := by
  decide +kernel
def t114130 : CertTree := (.conflictDup 6 8 8 10)
theorem t114130_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,9,5,10,4] [] [] t114130 = true := by
  decide +kernel
def t114129 : CertTree := (.conflictDup 0 3 3 5)
theorem t114129_ok : checkTreeNode 11 72 11 [1,2,10,6,7,8,9,5,0,4] [] [] t114129 = true := by
  decide +kernel
def t114128 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t114128_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,9,5,0,4] [10] [] t114128 = true := by
  decide +kernel
def t114127 : CertTree := (.branch false t152230 [(3,t152231),(4,t152232),(6,t152233)])
theorem t114127_ok : checkTreeNode 11 72 11 [1,2,6,0,0,7,0,5,10,4] [] [] t114127 = true := by
  dsimp only [t114127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152230_ok,t152231_ok,t152232_ok,t152233_ok]
  decide +kernel
def t114126 : CertTree := (.branch false t152226 [(3,t152227),(4,t152228),(8,t152229)])
theorem t114126_ok : checkTreeNode 11 72 11 [1,2,6,0,0,7,10,5,0,4] [] [] t114126 = true := by
  dsimp only [t114126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152226_ok,t152227_ok,t152228_ok,t152229_ok]
  decide +kernel
def t114125 : CertTree := (.branch false t152222 [(3,t152223),(6,t152224),(8,t152225)])
theorem t114125_ok : checkTreeNode 11 72 11 [1,2,6,0,10,7,0,5,0,4] [] [] t114125 = true := by
  dsimp only [t114125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152222_ok,t152223_ok,t152224_ok,t152225_ok]
  decide +kernel
def t114124 : CertTree := (.branch false t152218 [(4,t152219),(6,t152220),(8,t152221)])
theorem t114124_ok : checkTreeNode 11 72 11 [1,2,6,10,0,7,0,5,0,4] [] [] t114124 = true := by
  dsimp only [t114124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152218_ok,t152219_ok,t152220_ok,t152221_ok]
  decide +kernel
def t114123 : CertTree := (.dual 10002 [(395,p 0xa94941528e62268a41852082102),(789,p 0xa94941520e61a58a41852082102),(132,p 0x54a4a0890730d24420c2104),(263,p 0x15292810738d24420c2104),(132,p 0x2a525020e71a2108),(1842,p 0x294a)] [])
theorem t114123_ok : checkTreeNode 11 72 11 [1,2,6,0,0,7,0,5,0,4] [10] [] t114123 = true := by
  decide +kernel
def t114122 : CertTree := (.branch false t152214 [(3,t152215),(5,t152216),(6,t152217)])
theorem t114122_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,0,5,10,4] [] [] t114122 = true := by
  dsimp only [t114122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152214_ok,t152215_ok,t152216_ok,t152217_ok]
  decide +kernel
def t114121 : CertTree := (.branch false t152210 [(3,t152211),(5,t152212),(8,t152213)])
theorem t114121_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,10,5,0,4] [] [] t114121 = true := by
  dsimp only [t114121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152210_ok,t152211_ok,t152212_ok,t152213_ok]
  decide +kernel
def t114120 : CertTree := (.branch false t152206 [(3,t152207),(6,t152208),(8,t152209)])
theorem t114120_ok : checkTreeNode 11 72 11 [1,2,6,0,7,10,0,5,0,4] [] [] t114120 = true := by
  dsimp only [t114120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152206_ok,t152207_ok,t152208_ok,t152209_ok]
  decide +kernel
def t114119 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t114119_ok : checkTreeNode 11 72 11 [1,2,6,10,7,0,0,5,0,4] [] [] t114119 = true := by
  decide +kernel
def t114118 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t114118_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,0,5,0,4] [10] [] t114118 = true := by
  decide +kernel
def t114117 : CertTree := (.branch false t152203 [(2,t152204),(4,t152205)])
theorem t114117_ok : checkTreeNode 11 72 11 [1,2,0,8,0,9,5,7,6,4] [] [] t114117 = true := by
  dsimp only [t114117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152203_ok,t152204_ok,t152205_ok]
  decide +kernel
def t114116 : CertTree := (.branch false t152200 [(2,t152201),(3,t152202)])
theorem t114116_ok : checkTreeNode 11 72 11 [1,2,0,0,9,7,5,8,6,4] [] [] t114116 = true := by
  dsimp only [t114116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152200_ok,t152201_ok,t152202_ok]
  decide +kernel
def t114115 : CertTree := (.branch false t152197 [(2,t152198),(4,t152199)])
theorem t114115_ok : checkTreeNode 11 72 11 [1,2,0,9,0,7,5,8,6,4] [] [] t114115 = true := by
  dsimp only [t114115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152197_ok,t152198_ok,t152199_ok]
  decide +kernel
def t114114 : CertTree := (.branch false t152194 [(2,t152195),(7,t152196)])
theorem t114114_ok : checkTreeNode 11 72 11 [1,2,0,9,8,7,5,0,6,4] [] [] t114114 = true := by
  dsimp only [t114114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152194_ok,t152195_ok,t152196_ok]
  decide +kernel
def t114113 : CertTree := (.branch false t152191 [(2,t152192),(4,t152193)])
theorem t114113_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,5,9,6,4] [] [] t114113 = true := by
  dsimp only [t114113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152191_ok,t152192_ok,t152193_ok]
  decide +kernel
def t114112 : CertTree := (.branch false t152188 [(2,t152189),(7,t152190)])
theorem t114112_ok : checkTreeNode 11 72 11 [1,2,0,8,9,7,5,0,6,4] [] [] t114112 = true := by
  dsimp only [t114112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152188_ok,t152189_ok,t152190_ok]
  decide +kernel
def t114111 : CertTree := (.branch false t152185 [(2,t152186),(5,t152187)])
theorem t114111_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,5,8,6,4] [] [] t114111 = true := by
  dsimp only [t114111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152185_ok,t152186_ok,t152187_ok]
  decide +kernel
def t114110 : CertTree := (.branch false t152182 [(2,t152183),(7,t152184)])
theorem t114110_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,5,0,6,4] [] [] t114110 = true := by
  dsimp only [t114110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152182_ok,t152183_ok,t152184_ok]
  decide +kernel
def t114109 : CertTree := (.branch false t152179 [(2,t152180),(7,t152181)])
theorem t114109_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,5,0,6,4] [] [] t114109 = true := by
  dsimp only [t114109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152179_ok,t152180_ok,t152181_ok]
  decide +kernel
def t114108 : CertTree := (.advance 1 3 t152178)
theorem t114108_ok : checkTreeNode 11 72 11 [1,2,9,8,7,0,5,0,6,4] [] [] t114108 = true := by
  dsimp only [t114108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152178_ok]
  decide +kernel
def t114107 : CertTree := (.branch false t152174 [(2,t152175),(5,t152176),(7,t152177)])
theorem t114107_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,5,0,6,4] [9] [] t114107 = true := by
  dsimp only [t114107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152174_ok,t152175_ok,t152176_ok,t152177_ok]
  decide +kernel
def t114106 : CertTree := (.branch false t152171 [(2,t152172),(5,t152173)])
theorem t114106_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,5,8,6,4] [] [] t114106 = true := by
  dsimp only [t114106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152171_ok,t152172_ok,t152173_ok]
  decide +kernel
def t114105 : CertTree := (.branch false t152168 [(2,t152169),(4,t152170)])
theorem t114105_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,5,9,6,4] [] [] t114105 = true := by
  dsimp only [t114105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152168_ok,t152169_ok,t152170_ok]
  decide +kernel
def t114104 : CertTree := (.branch false t152165 [(2,t152166),(7,t152167)])
theorem t114104_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,5,0,6,4] [] [] t114104 = true := by
  dsimp only [t114104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152165_ok,t152166_ok,t152167_ok]
  decide +kernel
def t114103 : CertTree := (.advance 1 3 t152164)
theorem t114103_ok : checkTreeNode 11 72 11 [1,2,9,7,0,8,5,0,6,4] [] [] t114103 = true := by
  dsimp only [t114103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152164_ok]
  decide +kernel
def t114102 : CertTree := (.branch false t152161 [(2,t152162),(7,t152163)])
theorem t114102_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,5,0,6,4] [] [] t114102 = true := by
  dsimp only [t114102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152161_ok,t152162_ok,t152163_ok]
  decide +kernel
def t114101 : CertTree := (.advance 1 3 t152160)
theorem t114101_ok : checkTreeNode 11 72 11 [1,2,9,7,8,0,5,0,6,4] [] [] t114101 = true := by
  dsimp only [t114101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152160_ok]
  decide +kernel
def t75360 : CertTree := (.branch false t114155 [(2,t114156),(4,t114157)])
theorem t75360_ok : checkTreeNode 11 72 10 [1,2,0,6,0,9,8,5,7,4] [] [] t75360 = true := by
  dsimp only [t75360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114155_ok,t114156_ok,t114157_ok]
  decide +kernel
def t75359 : CertTree := (.branch false t114152 [(2,t114153),(5,t114154)])
theorem t75359_ok : checkTreeNode 11 72 10 [1,2,0,6,9,0,8,5,7,4] [] [] t75359 = true := by
  dsimp only [t75359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114152_ok,t114153_ok,t114154_ok]
  decide +kernel
def t75358 : CertTree := (.conflictDup 1 3 8 10)
theorem t75358_ok : checkTreeNode 11 72 10 [1,2,9,6,0,0,8,5,7,4] [] [] t75358 = true := by
  decide +kernel
def t75357 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75357_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,8,5,7,4] [9] [] t75357 = true := by
  decide +kernel
def t75356 : CertTree := (.branch false t114149 [(2,t114150),(4,t114151)])
theorem t75356_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,9,5,7,4] [] [] t75356 = true := by
  dsimp only [t75356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114149_ok,t114150_ok,t114151_ok]
  decide +kernel
def t75355 : CertTree := (.branch false t114146 [(2,t114147),(6,t114148)])
theorem t75355_ok : checkTreeNode 11 72 10 [1,2,0,6,9,8,0,5,7,4] [] [] t75355 = true := by
  dsimp only [t75355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114146_ok,t114147_ok,t114148_ok]
  decide +kernel
def t75354 : CertTree := (.conflictDup 1 3 8 10)
theorem t75354_ok : checkTreeNode 11 72 10 [1,2,9,6,0,8,0,5,7,4] [] [] t75354 = true := by
  decide +kernel
def t75353 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75353_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,0,5,7,4] [9] [] t75353 = true := by
  decide +kernel
def t75352 : CertTree := (.conflictDup 3 5 6 8)
theorem t75352_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,9,5,7,4] [] [] t75352 = true := by
  decide +kernel
def t75351 : CertTree := (.branch false t114143 [(2,t114144),(6,t114145)])
theorem t75351_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,0,5,7,4] [] [] t75351 = true := by
  dsimp only [t75351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114143_ok,t114144_ok,t114145_ok]
  decide +kernel
def t75350 : CertTree := (.conflictDup 1 3 8 10)
theorem t75350_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,0,5,7,4] [] [] t75350 = true := by
  decide +kernel
def t75349 : CertTree := (.dual 16 [(1,p 0x1544731431882c518828c2),(1,p 0x113c631431882c418820c2),(6,p 0x1e318c)] [])
theorem t75349_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,0,5,7,4] [9] [] t75349 = true := by
  decide +kernel
def t75348 : CertTree := (.branch false t114140 [(2,t114141),(4,t114142)])
theorem t75348_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,7,5,9,4] [] [] t75348 = true := by
  dsimp only [t75348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114140_ok,t114141_ok,t114142_ok]
  decide +kernel
def t75347 : CertTree := (.conflictDup 3 5 5 7)
theorem t75347_ok : checkTreeNode 11 72 10 [1,2,0,6,9,8,7,5,0,4] [] [] t75347 = true := by
  decide +kernel
def t75346 : CertTree := (.conflictDup 0 3 6 8)
theorem t75346_ok : checkTreeNode 11 72 10 [1,2,9,6,0,8,7,5,0,4] [] [] t75346 = true := by
  decide +kernel
def t75345 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75345_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,7,5,0,4] [9] [] t75345 = true := by
  decide +kernel
def t75344 : CertTree := (.conflictDup 3 5 7 9)
theorem t75344_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,7,5,9,4] [] [] t75344 = true := by
  decide +kernel
def t75343 : CertTree := (.branch false t114137 [(2,t114138),(8,t114139)])
theorem t75343_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,7,5,0,4] [] [] t75343 = true := by
  dsimp only [t75343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114137_ok,t114138_ok,t114139_ok]
  decide +kernel
def t75342 : CertTree := (.conflictDup 0 3 6 8)
theorem t75342_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,7,5,0,4] [] [] t75342 = true := by
  decide +kernel
def t75341 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t75341_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,7,5,0,4] [9] [] t75341 = true := by
  decide +kernel
def t75340 : CertTree := (.branch false t114134 [(2,t114135),(4,t114136)])
theorem t75340_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,9,5,8,4] [] [] t75340 = true := by
  dsimp only [t75340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114134_ok,t114135_ok,t114136_ok]
  decide +kernel
def t75339 : CertTree := (.branch false t114131 [(2,t114132),(6,t114133)])
theorem t75339_ok : checkTreeNode 11 72 10 [1,2,0,6,9,7,0,5,8,4] [] [] t75339 = true := by
  dsimp only [t75339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114131_ok,t114132_ok,t114133_ok]
  decide +kernel
def t75338 : CertTree := (.conflictDup 0 3 8 10)
theorem t75338_ok : checkTreeNode 11 72 10 [1,2,9,6,0,7,0,5,8,4] [] [] t75338 = true := by
  decide +kernel
def t75337 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75337_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,0,5,8,4] [9] [] t75337 = true := by
  decide +kernel
def t75336 : CertTree := (.conflictDup 6 8 8 10)
theorem t75336_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,8,5,9,4] [] [] t75336 = true := by
  decide +kernel
def t75335 : CertTree := (.conflictDup 3 5 5 7)
theorem t75335_ok : checkTreeNode 11 72 10 [1,2,0,6,9,7,8,5,0,4] [] [] t75335 = true := by
  decide +kernel
def t75334 : CertTree := (.conflictDup 2 4 5 7)
theorem t75334_ok : checkTreeNode 11 72 10 [1,2,9,6,0,7,8,5,0,4] [] [] t75334 = true := by
  decide +kernel
def t75333 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t75333_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,8,5,0,4] [9] [] t75333 = true := by
  decide +kernel
def t75332 : CertTree := (.conflictDup 3 5 7 9)
theorem t75332_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,0,5,9,4] [] [] t75332 = true := by
  decide +kernel
def t75331 : CertTree := (.conflictDup 3 5 6 8)
theorem t75331_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,9,5,0,4] [] [] t75331 = true := by
  decide +kernel
def t75330 : CertTree := (.conflictDup 2 4 4 6)
theorem t75330_ok : checkTreeNode 11 72 10 [1,2,9,6,8,7,0,5,0,4] [] [] t75330 = true := by
  decide +kernel
def t75329 : CertTree := (.dual 10000 [(769,p 0x54a4a0a94730839439c834518828c2),(385,p 0x1529282241cc24418820c2)] [])
theorem t75329_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,0,5,0,4] [9] [] t75329 = true := by
  decide +kernel
def t75328 : CertTree := (.conflictDup 3 5 8 10)
theorem t75328_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,0,5,9,4] [] [] t75328 = true := by
  decide +kernel
def t75327 : CertTree := (.branch false t114128 [(2,t114129),(8,t114130)])
theorem t75327_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,9,5,0,4] [] [] t75327 = true := by
  dsimp only [t75327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114128_ok,t114129_ok,t114130_ok]
  decide +kernel
def t75326 : CertTree := (.conflictDup 2 4 4 6)
theorem t75326_ok : checkTreeNode 11 72 10 [1,2,9,6,7,8,0,5,0,4] [] [] t75326 = true := by
  decide +kernel
def t75325 : CertTree := (.dual 10000 [(769,p 0x54a4a0a94730839439c834518828c2),(385,p 0x1529282241cc24418820c2)] [])
theorem t75325_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,0,5,0,4] [9] [] t75325 = true := by
  decide +kernel
def t75324 : CertTree := (.branch false t114123 [(3,t114124),(4,t114125),(6,t114126),(8,t114127)])
theorem t75324_ok : checkTreeNode 11 72 10 [1,2,6,0,0,7,0,5,0,4] [] [] t75324 = true := by
  dsimp only [t75324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114123_ok,t114124_ok,t114125_ok,t114126_ok,t114127_ok]
  decide +kernel
def t75323 : CertTree := (.branch false t114118 [(3,t114119),(5,t114120),(6,t114121),(8,t114122)])
theorem t75323_ok : checkTreeNode 11 72 10 [1,2,6,0,7,0,0,5,0,4] [] [] t75323 = true := by
  dsimp only [t75323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114118_ok,t114119_ok,t114120_ok,t114121_ok,t114122_ok]
  decide +kernel
def t75322 : CertTree := (.conflictDup 4 6 7 10)
theorem t75322_ok : checkTreeNode 11 72 10 [1,2,0,0,8,9,5,7,6,4] [] [] t75322 = true := by
  decide +kernel
def t75321 : CertTree := (.conflictDup 3 5 7 10)
theorem t75321_ok : checkTreeNode 11 72 10 [1,2,0,9,8,0,5,7,6,4] [] [] t75321 = true := by
  decide +kernel
def t75320 : CertTree := (.conflictDup 0 3 6 8)
theorem t75320_ok : checkTreeNode 11 72 10 [1,2,9,0,8,0,5,7,6,4] [] [] t75320 = true := by
  decide +kernel
def t75319 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75319_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,5,7,6,4] [9] [] t75319 = true := by
  decide +kernel
def t75318 : CertTree := (.advance 8 10 t114117)
theorem t75318_ok : checkTreeNode 11 72 10 [1,2,0,8,0,9,5,7,6,4] [] [] t75318 = true := by
  dsimp only [t75318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114117_ok]
  decide +kernel
def t75317 : CertTree := (.conflictDup 3 5 7 10)
theorem t75317_ok : checkTreeNode 11 72 10 [1,2,0,8,9,0,5,7,6,4] [] [] t75317 = true := by
  decide +kernel
def t75316 : CertTree := (.conflictDup 2 4 7 10)
theorem t75316_ok : checkTreeNode 11 72 10 [1,2,9,8,0,0,5,7,6,4] [] [] t75316 = true := by
  decide +kernel
def t75315 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75315_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,5,7,6,4] [9] [] t75315 = true := by
  decide +kernel
def t75314 : CertTree := (.advance 8 10 t114116)
theorem t75314_ok : checkTreeNode 11 72 10 [1,2,0,0,9,7,5,8,6,4] [] [] t75314 = true := by
  dsimp only [t75314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114116_ok]
  decide +kernel
def t75313 : CertTree := (.advance 8 10 t114115)
theorem t75313_ok : checkTreeNode 11 72 10 [1,2,0,9,0,7,5,8,6,4] [] [] t75313 = true := by
  dsimp only [t75313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114115_ok]
  decide +kernel
def t75312 : CertTree := (.conflictDup 0 3 5 7)
theorem t75312_ok : checkTreeNode 11 72 10 [1,2,9,0,0,7,5,8,6,4] [] [] t75312 = true := by
  decide +kernel
def t75311 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t75311_ok : checkTreeNode 11 72 10 [1,2,0,0,0,7,5,8,6,4] [9] [] t75311 = true := by
  decide +kernel
def t75310 : CertTree := (.conflictDup 4 6 7 9)
theorem t75310_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,5,9,6,4] [] [] t75310 = true := by
  decide +kernel
def t75309 : CertTree := (.advance 8 10 t114114)
theorem t75309_ok : checkTreeNode 11 72 10 [1,2,0,9,8,7,5,0,6,4] [] [] t75309 = true := by
  dsimp only [t75309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114114_ok]
  decide +kernel
def t75308 : CertTree := (.conflictDup 0 3 5 7)
theorem t75308_ok : checkTreeNode 11 72 10 [1,2,9,0,8,7,5,0,6,4] [] [] t75308 = true := by
  decide +kernel
def t75307 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t75307_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,5,0,6,4] [9] [] t75307 = true := by
  decide +kernel
def t75306 : CertTree := (.advance 8 10 t114113)
theorem t75306_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,5,9,6,4] [] [] t75306 = true := by
  dsimp only [t75306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114113_ok]
  decide +kernel
def t75305 : CertTree := (.advance 8 10 t114112)
theorem t75305_ok : checkTreeNode 11 72 10 [1,2,0,8,9,7,5,0,6,4] [] [] t75305 = true := by
  dsimp only [t75305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114112_ok]
  decide +kernel
def t75304 : CertTree := (.conflictDup 0 3 5 7)
theorem t75304_ok : checkTreeNode 11 72 10 [1,2,9,8,0,7,5,0,6,4] [] [] t75304 = true := by
  decide +kernel
def t75303 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t75303_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,5,0,6,4] [9] [] t75303 = true := by
  decide +kernel
def t75302 : CertTree := (.conflictDup 5 7 7 9)
theorem t75302_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,5,8,6,4] [] [] t75302 = true := by
  decide +kernel
def t75301 : CertTree := (.advance 8 10 t114111)
theorem t75301_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,5,8,6,4] [] [] t75301 = true := by
  dsimp only [t75301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114111_ok]
  decide +kernel
def t75300 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t75300_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,5,8,6,4] [] [] t75300 = true := by
  decide +kernel
def t75299 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75299_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,5,8,6,4] [9] [] t75299 = true := by
  decide +kernel
def t75298 : CertTree := (.conflictDup 4 6 7 9)
theorem t75298_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,5,9,6,4] [] [] t75298 = true := by
  decide +kernel
def t75297 : CertTree := (.advance 8 10 t114110)
theorem t75297_ok : checkTreeNode 11 72 10 [1,2,0,9,7,8,5,0,6,4] [] [] t75297 = true := by
  dsimp only [t75297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114110_ok]
  decide +kernel
def t75296 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t75296_ok : checkTreeNode 11 72 10 [1,2,9,0,7,8,5,0,6,4] [] [] t75296 = true := by
  decide +kernel
def t75295 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t75295_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,5,0,6,4] [9] [] t75295 = true := by
  decide +kernel
def t75294 : CertTree := (.conflictDup 3 5 7 9)
theorem t75294_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,5,9,6,4] [] [] t75294 = true := by
  decide +kernel
def t75293 : CertTree := (.advance 8 10 t114109)
theorem t75293_ok : checkTreeNode 11 72 10 [1,2,0,8,7,9,5,0,6,4] [] [] t75293 = true := by
  dsimp only [t75293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114109_ok]
  decide +kernel
def t75292 : CertTree := (.advance 8 10 t114108)
theorem t75292_ok : checkTreeNode 11 72 10 [1,2,9,8,7,0,5,0,6,4] [] [] t75292 = true := by
  dsimp only [t75292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114108_ok]
  decide +kernel
def t75291 : CertTree := (.advance 8 10 t114107)
theorem t75291_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,5,0,6,4] [9] [] t75291 = true := by
  dsimp only [t75291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114107_ok]
  decide +kernel
def t75290 : CertTree := (.conflictDup 5 7 7 9)
theorem t75290_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,5,8,6,4] [] [] t75290 = true := by
  decide +kernel
def t75289 : CertTree := (.advance 8 10 t114106)
theorem t75289_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,5,8,6,4] [] [] t75289 = true := by
  dsimp only [t75289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114106_ok]
  decide +kernel
def t75288 : CertTree := (.conflictDup 1 4 7 10)
theorem t75288_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,5,8,6,4] [] [] t75288 = true := by
  decide +kernel
def t75287 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75287_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,5,8,6,4] [9] [] t75287 = true := by
  decide +kernel
def t75286 : CertTree := (.advance 8 10 t114105)
theorem t75286_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,5,9,6,4] [] [] t75286 = true := by
  dsimp only [t75286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114105_ok]
  decide +kernel
def t75285 : CertTree := (.advance 8 10 t114104)
theorem t75285_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,5,0,6,4] [] [] t75285 = true := by
  dsimp only [t75285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114104_ok]
  decide +kernel
def t75284 : CertTree := (.advance 8 10 t114103)
theorem t75284_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,5,0,6,4] [] [] t75284 = true := by
  dsimp only [t75284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114103_ok]
  decide +kernel
def t75283 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t75283_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,5,0,6,4] [9] [] t75283 = true := by
  decide +kernel
def t75282 : CertTree := (.conflictDup 3 5 7 9)
theorem t75282_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,5,9,6,4] [] [] t75282 = true := by
  decide +kernel
def t75281 : CertTree := (.advance 8 10 t114102)
theorem t75281_ok : checkTreeNode 11 72 10 [1,2,0,7,8,9,5,0,6,4] [] [] t75281 = true := by
  dsimp only [t75281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114102_ok]
  decide +kernel
def t75280 : CertTree := (.advance 8 10 t114101)
theorem t75280_ok : checkTreeNode 11 72 10 [1,2,9,7,8,0,5,0,6,4] [] [] t75280 = true := by
  dsimp only [t75280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114101_ok]
  decide +kernel
def t75279 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t75279_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,5,0,6,4] [9] [] t75279 = true := by
  decide +kernel
def t42414 : CertTree := (.branch false t75357 [(2,t75358),(4,t75359),(5,t75360)])
theorem t42414_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,8,5,7,4] [] [] t42414 = true := by
  dsimp only [t42414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75357_ok,t75358_ok,t75359_ok,t75360_ok]
  decide +kernel
def t42413 : CertTree := (.branch false t75353 [(2,t75354),(4,t75355),(6,t75356)])
theorem t42413_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,0,5,7,4] [] [] t42413 = true := by
  dsimp only [t42413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75353_ok,t75354_ok,t75355_ok,t75356_ok]
  decide +kernel
def t42412 : CertTree := (.branch false t75349 [(2,t75350),(5,t75351),(6,t75352)])
theorem t42412_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,0,5,7,4] [] [] t42412 = true := by
  dsimp only [t42412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75349_ok,t75350_ok,t75351_ok,t75352_ok]
  decide +kernel
def t42411 : CertTree := (.conflictDup 0 3 8 10)
theorem t42411_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,0,5,7,4] [] [] t42411 = true := by
  decide +kernel
def t42410 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t42410_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,0,5,7,4] [8] [] t42410 = true := by
  decide +kernel
def t42409 : CertTree := (.conflictDup 6 8 8 10)
theorem t42409_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,5,8,4] [] [] t42409 = true := by
  decide +kernel
def t42408 : CertTree := (.branch false t75345 [(2,t75346),(4,t75347),(8,t75348)])
theorem t42408_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,7,5,0,4] [] [] t42408 = true := by
  dsimp only [t42408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75345_ok,t75346_ok,t75347_ok,t75348_ok]
  decide +kernel
def t42407 : CertTree := (.branch false t75341 [(2,t75342),(5,t75343),(8,t75344)])
theorem t42407_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,7,5,0,4] [] [] t42407 = true := by
  dsimp only [t42407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75341_ok,t75342_ok,t75343_ok,t75344_ok]
  decide +kernel
def t42406 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t42406_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,7,5,0,4] [] [] t42406 = true := by
  decide +kernel
def t42405 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t42405_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,5,0,4] [8] [] t42405 = true := by
  decide +kernel
def t42404 : CertTree := (.branch false t75337 [(2,t75338),(4,t75339),(6,t75340)])
theorem t42404_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,5,8,4] [] [] t42404 = true := by
  dsimp only [t42404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75337_ok,t75338_ok,t75339_ok,t75340_ok]
  decide +kernel
def t42403 : CertTree := (.branch false t75333 [(2,t75334),(4,t75335),(8,t75336)])
theorem t42403_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,8,5,0,4] [] [] t42403 = true := by
  dsimp only [t42403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75333_ok,t75334_ok,t75335_ok,t75336_ok]
  decide +kernel
def t42402 : CertTree := (.branch false t75329 [(2,t75330),(6,t75331),(8,t75332)])
theorem t42402_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,0,5,0,4] [] [] t42402 = true := by
  dsimp only [t42402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75329_ok,t75330_ok,t75331_ok,t75332_ok]
  decide +kernel
def t42401 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t42401_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,0,5,0,4] [] [] t42401 = true := by
  decide +kernel
def t42400 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t42400_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,5,0,4] [8] [] t42400 = true := by
  decide +kernel
def t42399 : CertTree := (.conflictDup 3 5 7 9)
theorem t42399_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,5,8,4] [] [] t42399 = true := by
  decide +kernel
def t42398 : CertTree := (.conflictDup 3 5 6 8)
theorem t42398_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,8,5,0,4] [] [] t42398 = true := by
  decide +kernel
def t42397 : CertTree := (.branch false t75325 [(2,t75326),(6,t75327),(8,t75328)])
theorem t42397_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,0,5,0,4] [] [] t42397 = true := by
  dsimp only [t42397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75325_ok,t75326_ok,t75327_ok,t75328_ok]
  decide +kernel
def t42396 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t42396_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,0,5,0,4] [] [] t42396 = true := by
  decide +kernel
def t42395 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t42395_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,5,0,4] [8] [] t42395 = true := by
  decide +kernel
def t42394 : CertTree := (.advance 0 3 t75324)
theorem t42394_ok : checkTreeNode 11 72 9 [1,2,6,0,0,7,0,5,0,4] [] [] t42394 = true := by
  dsimp only [t42394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75324_ok]
  decide +kernel
def t42393 : CertTree := (.advance 0 3 t75323)
theorem t42393_ok : checkTreeNode 11 72 9 [1,2,6,0,7,0,0,5,0,4] [] [] t42393 = true := by
  dsimp only [t42393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75323_ok]
  decide +kernel
def t42392 : CertTree := (.conflictDup 5 7 7 9)
theorem t42392_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,5,7,6,4] [] [] t42392 = true := by
  decide +kernel
def t42391 : CertTree := (.branch false t75319 [(2,t75320),(3,t75321),(5,t75322)])
theorem t42391_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,5,7,6,4] [] [] t42391 = true := by
  dsimp only [t42391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75319_ok,t75320_ok,t75321_ok,t75322_ok]
  decide +kernel
def t42390 : CertTree := (.branch false t75315 [(2,t75316),(4,t75317),(5,t75318)])
theorem t42390_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,5,7,6,4] [] [] t42390 = true := by
  dsimp only [t42390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75315_ok,t75316_ok,t75317_ok,t75318_ok]
  decide +kernel
def t42389 : CertTree := (.conflictDup 1 3 8 10)
theorem t42389_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,5,7,6,4] [] [] t42389 = true := by
  decide +kernel
def t42388 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t42388_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,5,7,6,4] [8] [] t42388 = true := by
  decide +kernel
def t42387 : CertTree := (.branch false t75311 [(2,t75312),(3,t75313),(4,t75314)])
theorem t42387_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,5,8,6,4] [] [] t42387 = true := by
  dsimp only [t42387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75311_ok,t75312_ok,t75313_ok,t75314_ok]
  decide +kernel
def t42386 : CertTree := (.branch false t75307 [(2,t75308),(3,t75309),(7,t75310)])
theorem t42386_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,5,0,6,4] [] [] t42386 = true := by
  dsimp only [t42386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75307_ok,t75308_ok,t75309_ok,t75310_ok]
  decide +kernel
def t42385 : CertTree := (.branch false t75303 [(2,t75304),(4,t75305),(7,t75306)])
theorem t42385_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,5,0,6,4] [] [] t42385 = true := by
  dsimp only [t42385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75303_ok,t75304_ok,t75305_ok,t75306_ok]
  decide +kernel
def t42384 : CertTree := (.conflictDup 1 3 8 10)
theorem t42384_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,5,0,6,4] [] [] t42384 = true := by
  decide +kernel
def t42383 : CertTree := (.dual 10002 [(667,p 0x54a41c4a0c3cd24418820c2),(2000,p 0x42103491c318818c2),(2666,p 0x2108162108)] [])
theorem t42383_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,5,0,6,4] [8] [] t42383 = true := by
  decide +kernel
def t42382 : CertTree := (.branch false t75299 [(2,t75300),(3,t75301),(5,t75302)])
theorem t42382_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,8,6,4] [] [] t42382 = true := by
  dsimp only [t42382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75299_ok,t75300_ok,t75301_ok,t75302_ok]
  decide +kernel
def t42381 : CertTree := (.branch false t75295 [(2,t75296),(3,t75297),(7,t75298)])
theorem t42381_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,5,0,6,4] [] [] t42381 = true := by
  dsimp only [t42381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75295_ok,t75296_ok,t75297_ok,t75298_ok]
  decide +kernel
def t42380 : CertTree := (.branch false t75291 [(2,t75292),(5,t75293),(7,t75294)])
theorem t42380_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,5,0,6,4] [] [] t42380 = true := by
  dsimp only [t42380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75291_ok,t75292_ok,t75293_ok,t75294_ok]
  decide +kernel
def t42379 : CertTree := (.conflictDup 1 3 8 10)
theorem t42379_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,5,0,6,4] [] [] t42379 = true := by
  decide +kernel
def t42378 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d2c418820c2),(1,p 0x4c841c78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t42378_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,0,6,4] [8] [] t42378 = true := by
  decide +kernel
def t42377 : CertTree := (.branch false t75287 [(2,t75288),(4,t75289),(5,t75290)])
theorem t42377_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,8,6,4] [] [] t42377 = true := by
  dsimp only [t42377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75287_ok,t75288_ok,t75289_ok,t75290_ok]
  decide +kernel
def t42376 : CertTree := (.branch false t75283 [(2,t75284),(4,t75285),(7,t75286)])
theorem t42376_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,5,0,6,4] [] [] t42376 = true := by
  dsimp only [t42376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75283_ok,t75284_ok,t75285_ok,t75286_ok]
  decide +kernel
def t42375 : CertTree := (.branch false t75279 [(2,t75280),(5,t75281),(7,t75282)])
theorem t42375_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,5,0,6,4] [] [] t42375 = true := by
  dsimp only [t42375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75279_ok,t75280_ok,t75281_ok,t75282_ok]
  decide +kernel
def t42374 : CertTree := (.conflictDup 1 3 8 10)
theorem t42374_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,5,0,6,4] [] [] t42374 = true := by
  decide +kernel
def t42373 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t42373_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,0,6,4] [8] [] t42373 = true := by
  decide +kernel
def t20195 : CertTree := (.branch false t42410 [(2,t42411),(4,t42412),(5,t42413),(6,t42414)])
theorem t20195_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,5,7,4] [] [] t20195 = true := by
  dsimp only [t20195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42410_ok,t42411_ok,t42412_ok,t42413_ok,t42414_ok]
  decide +kernel
def t20194 : CertTree := (.branch false t42405 [(2,t42406),(4,t42407),(5,t42408),(8,t42409)])
theorem t20194_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,7,5,0,4] [] [] t20194 = true := by
  dsimp only [t20194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42405_ok,t42406_ok,t42407_ok,t42408_ok,t42409_ok]
  decide +kernel
def t20193 : CertTree := (.branch false t42400 [(2,t42401),(4,t42402),(6,t42403),(8,t42404)])
theorem t20193_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,0,5,0,4] [] [] t20193 = true := by
  dsimp only [t20193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42400_ok,t42401_ok,t42402_ok,t42403_ok,t42404_ok]
  decide +kernel
def t20192 : CertTree := (.branch false t42395 [(2,t42396),(5,t42397),(6,t42398),(8,t42399)])
theorem t20192_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,0,5,0,4] [] [] t20192 = true := by
  dsimp only [t20192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42395_ok,t42396_ok,t42397_ok,t42398_ok,t42399_ok]
  decide +kernel
def t20191 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t20191_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,0,5,0,4] [] [] t20191 = true := by
  decide +kernel
def t20190 : CertTree := (.dual 7 [(1,p 0x1529282a89e31482c418820c2)] [])
theorem t20190_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,5,0,4] [7] [] t20190 = true := by
  decide +kernel
def t20189 : CertTree := (.dual 8 [(1,p 0x2279a58a41842082102),(1,p 0x89e6922106),(2,p 0x79a294a)] [])
theorem t20189_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,0,5,7,4] [] [] t20189 = true := by
  decide +kernel
def t20188 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t20188_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,7,5,0,4] [] [] t20188 = true := by
  decide +kernel
def t20187 : CertTree := (.advance 1 3 t42394)
theorem t20187_ok : checkTreeNode 11 72 8 [1,2,6,0,0,7,0,5,0,4] [] [] t20187 = true := by
  dsimp only [t20187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42394_ok]
  decide +kernel
def t20186 : CertTree := (.advance 1 3 t42393)
theorem t20186_ok : checkTreeNode 11 72 8 [1,2,6,0,7,0,0,5,0,4] [] [] t20186 = true := by
  dsimp only [t20186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42393_ok]
  decide +kernel
def t20185 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t20185_ok : checkTreeNode 11 72 8 [1,2,6,7,0,0,0,5,0,4] [] [] t20185 = true := by
  decide +kernel
def t20184 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t20184_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,0,5,0,4] [7] [] t20184 = true := by
  decide +kernel
def t20183 : CertTree := (.branch false t42388 [(2,t42389),(3,t42390),(4,t42391),(5,t42392)])
theorem t20183_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,7,6,4] [] [] t20183 = true := by
  dsimp only [t20183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42388_ok,t42389_ok,t42390_ok,t42391_ok,t42392_ok]
  decide +kernel
def t20182 : CertTree := (.branch false t42383 [(2,t42384),(3,t42385),(4,t42386),(7,t42387)])
theorem t20182_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,5,0,6,4] [] [] t20182 = true := by
  dsimp only [t20182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42383_ok,t42384_ok,t42385_ok,t42386_ok,t42387_ok]
  decide +kernel
def t20181 : CertTree := (.branch false t42378 [(2,t42379),(3,t42380),(5,t42381),(7,t42382)])
theorem t20181_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,5,0,6,4] [] [] t20181 = true := by
  dsimp only [t20181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42378_ok,t42379_ok,t42380_ok,t42381_ok,t42382_ok]
  decide +kernel
def t20180 : CertTree := (.branch false t42373 [(2,t42374),(4,t42375),(5,t42376),(7,t42377)])
theorem t20180_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,5,0,6,4] [] [] t20180 = true := by
  dsimp only [t20180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42373_ok,t42374_ok,t42375_ok,t42376_ok,t42377_ok]
  decide +kernel
def t20179 : CertTree := (.conflictDup 0 3 8 10)
theorem t20179_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,5,0,6,4] [] [] t20179 = true := by
  decide +kernel
def t20178 : CertTree := (.dual 10 [(1,p 0xa9483913cd2c418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x6962108)] [])
theorem t20178_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,0,6,4] [7] [] t20178 = true := by
  decide +kernel
def t7201 : CertTree := (.branch false t20190 [(2,t20191),(4,t20192),(5,t20193),(6,t20194),(8,t20195)])
theorem t7201_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,0,5,0,4] [] [] t7201 = true := by
  dsimp only [t7201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20190_ok,t20191_ok,t20192_ok,t20193_ok,t20194_ok,t20195_ok]
  decide +kernel
def t7200 : CertTree := (.branch false t20184 [(3,t20185),(4,t20186),(5,t20187),(6,t20188),(8,t20189)])
theorem t7200_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,0,5,0,4] [] [] t7200 = true := by
  dsimp only [t7200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20184_ok,t20185_ok,t20186_ok,t20187_ok,t20188_ok,t20189_ok]
  decide +kernel
def t7199 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t7199_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,5,0,4] [6] [] t7199 = true := by
  decide +kernel
def t7198 : CertTree := (.branch false t20178 [(2,t20179),(3,t20180),(4,t20181),(5,t20182),(7,t20183)])
theorem t7198_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,0,6,4] [] [] t7198 = true := by
  dsimp only [t7198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20178_ok,t20179_ok,t20180_ok,t20181_ok,t20182_ok,t20183_ok]
  decide +kernel
end Pure11L72
