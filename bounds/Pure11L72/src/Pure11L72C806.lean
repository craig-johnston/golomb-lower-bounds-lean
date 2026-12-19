import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230482 : CertTree := (.conflictDup 1 3 7 10)
theorem t230482_ok : checkTreeNode 11 72 19 [2,1,18,9,5,10,6,7,4,8] [] [] t230482 = true := by
  decide +kernel
def t230481 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230481_ok : checkTreeNode 11 72 19 [2,1,0,9,5,10,6,7,4,8] [18] [] t230481 = true := by
  decide +kernel
def t230155 : CertTree := (.branch false t230481 [(2,t230482)])
theorem t230155_ok : checkTreeNode 11 72 18 [2,1,0,9,5,10,6,7,4,8] [] [] t230155 = true := by
  dsimp only [t230155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230481_ok,t230482_ok]
  decide +kernel
def t229408 : CertTree := (.advance 6 9 t230155)
theorem t229408_ok : checkTreeNode 11 72 17 [2,1,0,9,5,10,6,7,4,8] [] [] t229408 = true := by
  dsimp only [t229408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230155_ok]
  decide +kernel
def t227513 : CertTree := (.advance 5 7 t229408)
theorem t227513_ok : checkTreeNode 11 72 16 [2,1,0,9,5,10,6,7,4,8] [] [] t227513 = true := by
  dsimp only [t227513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229408_ok]
  decide +kernel
def t223940 : CertTree := (.advance 4 6 t227513)
theorem t223940_ok : checkTreeNode 11 72 15 [2,1,0,9,5,10,6,7,4,8] [] [] t223940 = true := by
  dsimp only [t223940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227513_ok]
  decide +kernel
def t215502 : CertTree := (.advance 3 5 t223940)
theorem t215502_ok : checkTreeNode 11 72 14 [2,1,0,9,5,10,6,7,4,8] [] [] t215502 = true := by
  dsimp only [t215502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223940_ok]
  decide +kernel
def t215501 : CertTree := (.conflictDup 1 4 6 9)
theorem t215501_ok : checkTreeNode 11 72 14 [2,1,13,5,9,12,8,7,4,6] [] [] t215501 = true := by
  decide +kernel
def t215500 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215500_ok : checkTreeNode 11 72 14 [2,1,0,5,9,12,8,7,4,6] [13] [] t215500 = true := by
  decide +kernel
def t198229 : CertTree := (.advance 6 8 t215502)
theorem t198229_ok : checkTreeNode 11 72 13 [2,1,0,9,5,10,6,7,4,8] [] [] t198229 = true := by
  dsimp only [t198229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215502_ok]
  decide +kernel
def t198228 : CertTree := (.conflictDup 4 6 6 8)
theorem t198228_ok : checkTreeNode 11 72 13 [2,1,7,0,5,12,6,11,4,9] [] [] t198228 = true := by
  decide +kernel
def t198227 : CertTree := (.conflictDup 2 5 7 10)
theorem t198227_ok : checkTreeNode 11 72 13 [2,1,7,12,5,0,6,11,4,9] [] [] t198227 = true := by
  decide +kernel
def t198226 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198226_ok : checkTreeNode 11 72 13 [2,1,7,0,5,0,6,11,4,9] [12] [] t198226 = true := by
  decide +kernel
def t198225 : CertTree := (.conflictDup 4 6 7 9)
theorem t198225_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,6,12,4,9] [] [] t198225 = true := by
  decide +kernel
def t198224 : CertTree := (.conflictDup 3 5 5 7)
theorem t198224_ok : checkTreeNode 11 72 13 [2,1,7,12,5,11,6,0,4,9] [] [] t198224 = true := by
  decide +kernel
def t198223 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t198223_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,6,0,4,9] [12] [] t198223 = true := by
  decide +kernel
def t198222 : CertTree := (.branch false t215500 [(2,t215501)])
theorem t198222_ok : checkTreeNode 11 72 13 [2,1,0,5,9,12,8,7,4,6] [] [] t198222 = true := by
  dsimp only [t198222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215500_ok,t215501_ok]
  decide +kernel
def t198221 : CertTree := (.conflictDup 2 4 7 10)
theorem t198221_ok : checkTreeNode 11 72 13 [2,1,12,5,9,0,8,7,4,6] [] [] t198221 = true := by
  decide +kernel
def t198220 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198220_ok : checkTreeNode 11 72 13 [2,1,0,5,9,0,8,7,4,6] [12] [] t198220 = true := by
  decide +kernel
def t198219 : CertTree := (.conflictDup 4 6 6 9)
theorem t198219_ok : checkTreeNode 11 72 13 [2,1,0,5,8,12,9,7,4,6] [] [] t198219 = true := by
  decide +kernel
def t198218 : CertTree := (.conflictDup 2 4 7 10)
theorem t198218_ok : checkTreeNode 11 72 13 [2,1,12,5,8,0,9,7,4,6] [] [] t198218 = true := by
  decide +kernel
def t198217 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198217_ok : checkTreeNode 11 72 13 [2,1,0,5,8,0,9,7,4,6] [12] [] t198217 = true := by
  decide +kernel
def t198216 : CertTree := (.conflictDup 1 3 7 9)
theorem t198216_ok : checkTreeNode 11 72 13 [2,1,12,5,11,7,8,9,4,6] [] [] t198216 = true := by
  decide +kernel
def t198215 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198215_ok : checkTreeNode 11 72 13 [2,1,0,5,11,7,8,9,4,6] [12] [] t198215 = true := by
  decide +kernel
def t170512 : CertTree := (.advance 8 10 t198229)
theorem t170512_ok : checkTreeNode 11 72 12 [2,1,0,9,5,10,6,7,4,8] [] [] t170512 = true := by
  dsimp only [t170512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198229_ok]
  decide +kernel
def t170511 : CertTree := (.branch false t198226 [(3,t198227),(5,t198228)])
theorem t170511_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,6,11,4,9] [] [] t170511 = true := by
  dsimp only [t170511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198226_ok,t198227_ok,t198228_ok]
  decide +kernel
def t170510 : CertTree := (.branch false t198223 [(3,t198224),(7,t198225)])
theorem t170510_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,6,0,4,9] [] [] t170510 = true := by
  dsimp only [t170510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198223_ok,t198224_ok,t198225_ok]
  decide +kernel
def t170509 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t170509_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,6,0,4,9] [] [] t170509 = true := by
  decide +kernel
def t170508 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t170508_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,6,0,4,9] [11] [] t170508 = true := by
  decide +kernel
def t170507 : CertTree := (.branch false t198220 [(2,t198221),(5,t198222)])
theorem t170507_ok : checkTreeNode 11 72 12 [2,1,0,5,9,0,8,7,4,6] [] [] t170507 = true := by
  dsimp only [t170507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198220_ok,t198221_ok,t198222_ok]
  decide +kernel
def t170506 : CertTree := (.branch false t198217 [(2,t198218),(5,t198219)])
theorem t170506_ok : checkTreeNode 11 72 12 [2,1,0,5,8,0,9,7,4,6] [] [] t170506 = true := by
  dsimp only [t170506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198217_ok,t198218_ok,t198219_ok]
  decide +kernel
def t170505 : CertTree := (.conflictDup 3 6 6 10)
theorem t170505_ok : checkTreeNode 11 72 12 [2,1,0,5,11,9,7,8,4,6] [] [] t170505 = true := by
  decide +kernel
def t170504 : CertTree := (.conflictDup 1 3 7 9)
theorem t170504_ok : checkTreeNode 11 72 12 [2,1,11,5,0,9,7,8,4,6] [] [] t170504 = true := by
  decide +kernel
def t170503 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170503_ok : checkTreeNode 11 72 12 [2,1,0,5,0,9,7,8,4,6] [11] [] t170503 = true := by
  decide +kernel
def t170502 : CertTree := (.conflictDup 5 7 7 10)
theorem t170502_ok : checkTreeNode 11 72 12 [2,1,0,5,9,11,7,8,4,6] [] [] t170502 = true := by
  decide +kernel
def t170501 : CertTree := (.conflictDup 1 3 7 9)
theorem t170501_ok : checkTreeNode 11 72 12 [2,1,11,5,9,0,7,8,4,6] [] [] t170501 = true := by
  decide +kernel
def t170500 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170500_ok : checkTreeNode 11 72 12 [2,1,0,5,9,0,7,8,4,6] [11] [] t170500 = true := by
  decide +kernel
def t170499 : CertTree := (.conflictDup 4 6 7 10)
theorem t170499_ok : checkTreeNode 11 72 12 [2,1,0,5,11,8,7,9,4,6] [] [] t170499 = true := by
  decide +kernel
def t170498 : CertTree := (.conflictDup 0 4 7 10)
theorem t170498_ok : checkTreeNode 11 72 12 [2,1,11,5,0,8,7,9,4,6] [] [] t170498 = true := by
  decide +kernel
def t170497 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170497_ok : checkTreeNode 11 72 12 [2,1,0,5,0,8,7,9,4,6] [11] [] t170497 = true := by
  decide +kernel
def t170496 : CertTree := (.conflictDup 5 7 7 9)
theorem t170496_ok : checkTreeNode 11 72 12 [2,1,0,5,9,8,7,11,4,6] [] [] t170496 = true := by
  decide +kernel
def t170495 : CertTree := (.conflictDup 1 4 4 6)
theorem t170495_ok : checkTreeNode 11 72 12 [2,1,11,5,9,8,7,0,4,6] [] [] t170495 = true := by
  decide +kernel
def t170494 : CertTree := (.dual 10003 [(1429,p 0x2a520e2c418820c2),(1428,p 0x4210)] [])
theorem t170494_ok : checkTreeNode 11 72 12 [2,1,0,5,9,8,7,0,4,6] [11] [] t170494 = true := by
  decide +kernel
def t170493 : CertTree := (.conflictDup 3 6 6 9)
theorem t170493_ok : checkTreeNode 11 72 12 [2,1,0,5,8,9,7,11,4,6] [] [] t170493 = true := by
  decide +kernel
def t170492 : CertTree := (.conflictDup 2 4 5 7)
theorem t170492_ok : checkTreeNode 11 72 12 [2,1,11,5,8,9,7,0,4,6] [] [] t170492 = true := by
  decide +kernel
def t170491 : CertTree := (.dual 10003 [(1429,p 0x2a520e2c418820c2),(1428,p 0x4210)] [])
theorem t170491_ok : checkTreeNode 11 72 12 [2,1,0,5,8,9,7,0,4,6] [11] [] t170491 = true := by
  decide +kernel
def t170490 : CertTree := (.conflictDup 4 6 7 10)
theorem t170490_ok : checkTreeNode 11 72 12 [2,1,0,5,11,7,9,8,4,6] [] [] t170490 = true := by
  decide +kernel
def t170489 : CertTree := (.conflictDup 1 3 7 9)
theorem t170489_ok : checkTreeNode 11 72 12 [2,1,11,5,0,7,9,8,4,6] [] [] t170489 = true := by
  decide +kernel
def t170488 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170488_ok : checkTreeNode 11 72 12 [2,1,0,5,0,7,9,8,4,6] [11] [] t170488 = true := by
  decide +kernel
def t170487 : CertTree := (.conflictDup 5 7 7 10)
theorem t170487_ok : checkTreeNode 11 72 12 [2,1,0,5,9,7,11,8,4,6] [] [] t170487 = true := by
  decide +kernel
def t170486 : CertTree := (.conflictDup 1 3 7 9)
theorem t170486_ok : checkTreeNode 11 72 12 [2,1,11,5,9,7,0,8,4,6] [] [] t170486 = true := by
  decide +kernel
def t170485 : CertTree := (.dual 8 [(1,p 0x54839839ca2c418820c2),(1,p 0x739c18c6)] [])
theorem t170485_ok : checkTreeNode 11 72 12 [2,1,0,5,9,7,0,8,4,6] [11] [] t170485 = true := by
  decide +kernel
def t170484 : CertTree := (.branch false t198215 [(2,t198216)])
theorem t170484_ok : checkTreeNode 11 72 12 [2,1,0,5,11,7,8,9,4,6] [] [] t170484 = true := by
  dsimp only [t170484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198215_ok,t198216_ok]
  decide +kernel
def t170483 : CertTree := (.conflictDup 0 4 7 10)
theorem t170483_ok : checkTreeNode 11 72 12 [2,1,11,5,0,7,8,9,4,6] [] [] t170483 = true := by
  decide +kernel
def t170482 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170482_ok : checkTreeNode 11 72 12 [2,1,0,5,0,7,8,9,4,6] [11] [] t170482 = true := by
  decide +kernel
def t170481 : CertTree := (.conflictDup 3 6 7 10)
theorem t170481_ok : checkTreeNode 11 72 12 [2,1,0,5,9,7,8,11,4,6] [] [] t170481 = true := by
  decide +kernel
def t170480 : CertTree := (.conflictDup 2 4 4 6)
theorem t170480_ok : checkTreeNode 11 72 12 [2,1,11,5,9,7,8,0,4,6] [] [] t170480 = true := by
  decide +kernel
def t170479 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170479_ok : checkTreeNode 11 72 12 [2,1,0,5,9,7,8,0,4,6] [11] [] t170479 = true := by
  decide +kernel
def t170478 : CertTree := (.conflictDup 4 6 7 9)
theorem t170478_ok : checkTreeNode 11 72 12 [2,1,0,5,8,7,9,11,4,6] [] [] t170478 = true := by
  decide +kernel
def t170477 : CertTree := (.conflictDup 2 4 5 7)
theorem t170477_ok : checkTreeNode 11 72 12 [2,1,11,5,8,7,9,0,4,6] [] [] t170477 = true := by
  decide +kernel
def t170476 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170476_ok : checkTreeNode 11 72 12 [2,1,0,5,8,7,9,0,4,6] [11] [] t170476 = true := by
  decide +kernel
def t170475 : CertTree := (.conflictDup 5 7 7 10)
theorem t170475_ok : checkTreeNode 11 72 12 [2,1,0,5,7,11,8,9,4,6] [] [] t170475 = true := by
  decide +kernel
def t170474 : CertTree := (.conflictDup 0 4 7 10)
theorem t170474_ok : checkTreeNode 11 72 12 [2,1,11,5,7,0,8,9,4,6] [] [] t170474 = true := by
  decide +kernel
def t170473 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170473_ok : checkTreeNode 11 72 12 [2,1,0,5,7,0,8,9,4,6] [11] [] t170473 = true := by
  decide +kernel
def t170472 : CertTree := (.conflictDup 3 6 7 10)
theorem t170472_ok : checkTreeNode 11 72 12 [2,1,0,5,7,9,8,11,4,6] [] [] t170472 = true := by
  decide +kernel
def t170471 : CertTree := (.conflictDup 1 4 5 7)
theorem t170471_ok : checkTreeNode 11 72 12 [2,1,11,5,7,9,8,0,4,6] [] [] t170471 = true := by
  decide +kernel
def t170470 : CertTree := (.dual 10003 [(1429,p 0x2a520e2c418820c2),(1428,p 0x4210)] [])
theorem t170470_ok : checkTreeNode 11 72 12 [2,1,0,5,7,9,8,0,4,6] [11] [] t170470 = true := by
  decide +kernel
def t170469 : CertTree := (.conflictDup 5 7 7 10)
theorem t170469_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,11,9,4,6] [] [] t170469 = true := by
  decide +kernel
def t170468 : CertTree := (.conflictDup 0 4 7 10)
theorem t170468_ok : checkTreeNode 11 72 12 [2,1,11,5,7,8,0,9,4,6] [] [] t170468 = true := by
  decide +kernel
def t170467 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170467_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,0,9,4,6] [11] [] t170467 = true := by
  decide +kernel
def t170466 : CertTree := (.conflictDup 4 6 7 9)
theorem t170466_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,9,11,4,6] [] [] t170466 = true := by
  decide +kernel
def t170465 : CertTree := (.conflictDup 1 4 5 7)
theorem t170465_ok : checkTreeNode 11 72 12 [2,1,11,5,7,8,9,0,4,6] [] [] t170465 = true := by
  decide +kernel
def t170464 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170464_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,9,0,4,6] [11] [] t170464 = true := by
  decide +kernel
def t134506 : CertTree := (.conflictDup 4 6 7 9)
theorem t134506_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,6,10,4,7] [] [] t134506 = true := by
  decide +kernel
def t134505 : CertTree := (.conflictDup 1 3 8 10)
theorem t134505_ok : checkTreeNode 11 72 11 [2,1,10,8,5,9,6,0,4,7] [] [] t134505 = true := by
  decide +kernel
def t134504 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134504_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,6,0,4,7] [10] [] t134504 = true := by
  decide +kernel
def t134503 : CertTree := (.advance 7 9 t170512)
theorem t134503_ok : checkTreeNode 11 72 11 [2,1,0,9,5,10,6,7,4,8] [] [] t134503 = true := by
  dsimp only [t134503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170512_ok]
  decide +kernel
def t134502 : CertTree := (.conflictDup 2 4 7 10)
theorem t134502_ok : checkTreeNode 11 72 11 [2,1,10,9,5,0,6,7,4,8] [] [] t134502 = true := by
  decide +kernel
def t134501 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134501_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,6,7,4,8] [10] [] t134501 = true := by
  decide +kernel
def t134500 : CertTree := (.branch false t170508 [(3,t170509),(5,t170510),(7,t170511)])
theorem t134500_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,6,0,4,9] [] [] t134500 = true := by
  dsimp only [t134500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170508_ok,t170509_ok,t170510_ok,t170511_ok]
  decide +kernel
def t134499 : CertTree := (.conflictDup 3 5 7 9)
theorem t134499_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,7,10,4,8] [] [] t134499 = true := by
  decide +kernel
def t134498 : CertTree := (.conflictDup 0 3 5 7)
theorem t134498_ok : checkTreeNode 11 72 11 [2,1,10,9,5,6,7,0,4,8] [] [] t134498 = true := by
  decide +kernel
def t134497 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134497_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,7,0,4,8] [10] [] t134497 = true := by
  decide +kernel
def t134496 : CertTree := (.conflictDup 3 6 7 10)
theorem t134496_ok : checkTreeNode 11 72 11 [2,1,0,6,5,10,7,9,4,8] [] [] t134496 = true := by
  decide +kernel
def t134495 : CertTree := (.conflictDup 2 5 7 10)
theorem t134495_ok : checkTreeNode 11 72 11 [2,1,10,6,5,0,7,9,4,8] [] [] t134495 = true := by
  decide +kernel
def t134494 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134494_ok : checkTreeNode 11 72 11 [2,1,0,6,5,0,7,9,4,8] [10] [] t134494 = true := by
  decide +kernel
def t134493 : CertTree := (.conflictDup 4 6 7 9)
theorem t134493_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,7,10,4,8] [] [] t134493 = true := by
  decide +kernel
def t134492 : CertTree := (.conflictDup 2 4 5 7)
theorem t134492_ok : checkTreeNode 11 72 11 [2,1,10,6,5,9,7,0,4,8] [] [] t134492 = true := by
  decide +kernel
def t134491 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134491_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,7,0,4,8] [10] [] t134491 = true := by
  decide +kernel
def t134490 : CertTree := (.conflictDup 3 6 7 10)
theorem t134490_ok : checkTreeNode 11 72 11 [2,1,0,6,5,10,7,8,4,9] [] [] t134490 = true := by
  decide +kernel
def t134489 : CertTree := (.conflictDup 0 3 8 10)
theorem t134489_ok : checkTreeNode 11 72 11 [2,1,10,6,5,0,7,8,4,9] [] [] t134489 = true := by
  decide +kernel
def t134488 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134488_ok : checkTreeNode 11 72 11 [2,1,0,6,5,0,7,8,4,9] [10] [] t134488 = true := by
  decide +kernel
def t134487 : CertTree := (.advance 7 9 t170507)
theorem t134487_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,8,7,4,6] [] [] t134487 = true := by
  dsimp only [t134487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170507_ok]
  decide +kernel
def t134486 : CertTree := (.advance 7 9 t170506)
theorem t134486_ok : checkTreeNode 11 72 11 [2,1,0,5,8,0,9,7,4,6] [] [] t134486 = true := by
  dsimp only [t134486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170506_ok]
  decide +kernel
def t134485 : CertTree := (.branch false t170503 [(2,t170504),(4,t170505)])
theorem t134485_ok : checkTreeNode 11 72 11 [2,1,0,5,0,9,7,8,4,6] [] [] t134485 = true := by
  dsimp only [t134485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170503_ok,t170504_ok,t170505_ok]
  decide +kernel
def t134484 : CertTree := (.branch false t170500 [(2,t170501),(5,t170502)])
theorem t134484_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,7,8,4,6] [] [] t134484 = true := by
  dsimp only [t134484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170500_ok,t170501_ok,t170502_ok]
  decide +kernel
def t134483 : CertTree := (.branch false t170497 [(2,t170498),(4,t170499)])
theorem t134483_ok : checkTreeNode 11 72 11 [2,1,0,5,0,8,7,9,4,6] [] [] t134483 = true := by
  dsimp only [t134483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170497_ok,t170498_ok,t170499_ok]
  decide +kernel
def t134482 : CertTree := (.branch false t170494 [(2,t170495),(7,t170496)])
theorem t134482_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,7,0,4,6] [] [] t134482 = true := by
  dsimp only [t134482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170494_ok,t170495_ok,t170496_ok]
  decide +kernel
def t134481 : CertTree := (.branch false t170491 [(2,t170492),(7,t170493)])
theorem t134481_ok : checkTreeNode 11 72 11 [2,1,0,5,8,9,7,0,4,6] [] [] t134481 = true := by
  dsimp only [t134481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170491_ok,t170492_ok,t170493_ok]
  decide +kernel
def t134480 : CertTree := (.branch false t170488 [(2,t170489),(4,t170490)])
theorem t134480_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,9,8,4,6] [] [] t134480 = true := by
  dsimp only [t134480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170488_ok,t170489_ok,t170490_ok]
  decide +kernel
def t134479 : CertTree := (.branch false t170485 [(2,t170486),(6,t170487)])
theorem t134479_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,0,8,4,6] [] [] t134479 = true := by
  dsimp only [t134479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170485_ok,t170486_ok,t170487_ok]
  decide +kernel
def t134478 : CertTree := (.branch false t170482 [(2,t170483),(4,t170484)])
theorem t134478_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,8,9,4,6] [] [] t134478 = true := by
  dsimp only [t134478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170482_ok,t170483_ok,t170484_ok]
  decide +kernel
def t134477 : CertTree := (.branch false t170479 [(2,t170480),(7,t170481)])
theorem t134477_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,8,0,4,6] [] [] t134477 = true := by
  dsimp only [t134477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170479_ok,t170480_ok,t170481_ok]
  decide +kernel
def t134476 : CertTree := (.branch false t170476 [(2,t170477),(7,t170478)])
theorem t134476_ok : checkTreeNode 11 72 11 [2,1,0,5,8,7,9,0,4,6] [] [] t134476 = true := by
  dsimp only [t134476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170476_ok,t170477_ok,t170478_ok]
  decide +kernel
def t134475 : CertTree := (.branch false t170473 [(2,t170474),(5,t170475)])
theorem t134475_ok : checkTreeNode 11 72 11 [2,1,0,5,7,0,8,9,4,6] [] [] t134475 = true := by
  dsimp only [t134475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170473_ok,t170474_ok,t170475_ok]
  decide +kernel
def t134474 : CertTree := (.branch false t170470 [(2,t170471),(7,t170472)])
theorem t134474_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,8,0,4,6] [] [] t134474 = true := by
  dsimp only [t134474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170470_ok,t170471_ok,t170472_ok]
  decide +kernel
def t134473 : CertTree := (.branch false t170467 [(2,t170468),(6,t170469)])
theorem t134473_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,0,9,4,6] [] [] t134473 = true := by
  dsimp only [t134473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170467_ok,t170468_ok,t170469_ok]
  decide +kernel
def t134472 : CertTree := (.branch false t170464 [(2,t170465),(7,t170466)])
theorem t134472_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,9,0,4,6] [] [] t134472 = true := by
  dsimp only [t134472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170464_ok,t170465_ok,t170466_ok]
  decide +kernel
def t95481 : CertTree := (.conflictDup 4 6 6 8)
theorem t95481_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,6,8,4,7] [] [] t95481 = true := by
  decide +kernel
def t95480 : CertTree := (.conflictDup 3 5 6 8)
theorem t95480_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,6,8,4,7] [] [] t95480 = true := by
  decide +kernel
def t95479 : CertTree := (.conflictDup 0 3 7 9)
theorem t95479_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,6,8,4,7] [] [] t95479 = true := by
  decide +kernel
def t95478 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95478_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,6,8,4,7] [9] [] t95478 = true := by
  decide +kernel
def t95477 : CertTree := (.conflictDup 4 6 7 9)
theorem t95477_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,6,9,4,7] [] [] t95477 = true := by
  decide +kernel
def t95476 : CertTree := (.conflictDup 3 5 5 7)
theorem t95476_ok : checkTreeNode 11 72 10 [2,1,0,9,5,8,6,0,4,7] [] [] t95476 = true := by
  decide +kernel
def t95475 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t95475_ok : checkTreeNode 11 72 10 [2,1,9,0,5,8,6,0,4,7] [] [] t95475 = true := by
  decide +kernel
def t95474 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95474_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,6,0,4,7] [9] [] t95474 = true := by
  decide +kernel
def t95473 : CertTree := (.conflictDup 3 5 7 9)
theorem t95473_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,6,9,4,7] [] [] t95473 = true := by
  decide +kernel
def t95472 : CertTree := (.branch false t134504 [(2,t134505),(7,t134506)])
theorem t95472_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,6,0,4,7] [] [] t95472 = true := by
  dsimp only [t95472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134504_ok,t134505_ok,t134506_ok]
  decide +kernel
def t95471 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t95471_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,6,0,4,7] [] [] t95471 = true := by
  decide +kernel
def t95470 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95470_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,6,0,4,7] [9] [] t95470 = true := by
  decide +kernel
def t95469 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95469_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,6,7,4,8] [] [] t95469 = true := by
  decide +kernel
def t95468 : CertTree := (.branch false t134501 [(2,t134502),(5,t134503)])
theorem t95468_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,6,7,4,8] [] [] t95468 = true := by
  dsimp only [t95468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134501_ok,t134502_ok,t134503_ok]
  decide +kernel
def t95467 : CertTree := (.conflictDup 0 3 8 10)
theorem t95467_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,6,7,4,8] [] [] t95467 = true := by
  decide +kernel
def t95466 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95466_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,6,7,4,8] [9] [] t95466 = true := by
  decide +kernel
def t95465 : CertTree := (.conflictDup 4 6 8 10)
theorem t95465_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,6,0,4,9] [] [] t95465 = true := by
  decide +kernel
def t95464 : CertTree := (.conflictDup 4 6 7 9)
theorem t95464_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,6,9,4,0] [] [] t95464 = true := by
  decide +kernel
def t95463 : CertTree := (.conflictDup 0 4 4 7)
theorem t95463_ok : checkTreeNode 11 72 10 [2,1,9,7,5,8,6,0,4,0] [] [] t95463 = true := by
  decide +kernel
def t95462 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95462_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,6,0,4,0] [9] [] t95462 = true := by
  decide +kernel
def t95461 : CertTree := (.advance 0 3 t134500)
theorem t95461_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,6,0,4,9] [] [] t95461 = true := by
  dsimp only [t95461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134500_ok]
  decide +kernel
def t95460 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831468a41852082902),(1111,p 0xa528318c),(4445,p 0x5294)] [])
theorem t95460_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,6,9,4,0] [] [] t95460 = true := by
  decide +kernel
def t95459 : CertTree := (.dual 16 [(1,p 0xa94a495290712830941478c41862082902),(2,p 0x2a52924c841c2908),(8,p 0x5294)] [])
theorem t95459_ok : checkTreeNode 11 72 10 [2,1,7,0,5,9,6,0,4,0] [] [] t95459 = true := by
  decide +kernel
def t95458 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t95458_ok : checkTreeNode 11 72 10 [2,1,7,9,5,0,6,0,4,0] [] [] t95458 = true := by
  decide +kernel
def t95457 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t95457_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,6,0,4,0] [9] [] t95457 = true := by
  decide +kernel
def t95456 : CertTree := (.conflictDup 5 7 7 9)
theorem t95456_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,7,9,4,8] [] [] t95456 = true := by
  decide +kernel
def t95455 : CertTree := (.branch false t134497 [(2,t134498),(7,t134499)])
theorem t95455_ok : checkTreeNode 11 72 10 [2,1,0,9,5,6,7,0,4,8] [] [] t95455 = true := by
  dsimp only [t95455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134497_ok,t134498_ok,t134499_ok]
  decide +kernel
def t95454 : CertTree := (.conflictDup 0 3 8 10)
theorem t95454_ok : checkTreeNode 11 72 10 [2,1,9,0,5,6,7,0,4,8] [] [] t95454 = true := by
  decide +kernel
def t95453 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95453_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,7,0,4,8] [9] [] t95453 = true := by
  decide +kernel
def t95452 : CertTree := (.branch false t134494 [(2,t134495),(5,t134496)])
theorem t95452_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,7,9,4,8] [] [] t95452 = true := by
  dsimp only [t95452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134494_ok,t134495_ok,t134496_ok]
  decide +kernel
def t95451 : CertTree := (.branch false t134491 [(2,t134492),(7,t134493)])
theorem t95451_ok : checkTreeNode 11 72 10 [2,1,0,6,5,9,7,0,4,8] [] [] t95451 = true := by
  dsimp only [t95451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134491_ok,t134492_ok,t134493_ok]
  decide +kernel
def t95450 : CertTree := (.conflictDup 0 3 8 10)
theorem t95450_ok : checkTreeNode 11 72 10 [2,1,9,6,5,0,7,0,4,8] [] [] t95450 = true := by
  decide +kernel
def t95449 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95449_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,7,0,4,8] [9] [] t95449 = true := by
  decide +kernel
def t95448 : CertTree := (.branch false t134488 [(2,t134489),(5,t134490)])
theorem t95448_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,7,8,4,9] [] [] t95448 = true := by
  dsimp only [t95448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134488_ok,t134489_ok,t134490_ok]
  decide +kernel
def t95447 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95447_ok : checkTreeNode 11 72 10 [2,1,0,6,5,9,7,8,4,0] [] [] t95447 = true := by
  decide +kernel
def t95446 : CertTree := (.conflictDup 0 3 7 9)
theorem t95446_ok : checkTreeNode 11 72 10 [2,1,9,6,5,0,7,8,4,0] [] [] t95446 = true := by
  decide +kernel
def t95445 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t95445_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,7,8,4,0] [9] [] t95445 = true := by
  decide +kernel
def t95444 : CertTree := (.conflictDup 4 6 8 10)
theorem t95444_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,7,0,4,9] [] [] t95444 = true := by
  decide +kernel
def t95443 : CertTree := (.conflictDup 4 6 7 9)
theorem t95443_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,7,9,4,0] [] [] t95443 = true := by
  decide +kernel
def t95442 : CertTree := (.conflictDup 2 4 5 7)
theorem t95442_ok : checkTreeNode 11 72 10 [2,1,9,6,5,8,7,0,4,0] [] [] t95442 = true := by
  decide +kernel
def t95441 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95441_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,7,0,4,0] [9] [] t95441 = true := by
  decide +kernel
def t95440 : CertTree := (.conflictDup 5 7 7 10)
theorem t95440_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,8,7,4,6] [] [] t95440 = true := by
  decide +kernel
def t95439 : CertTree := (.advance 8 10 t134487)
theorem t95439_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,8,7,4,6] [] [] t95439 = true := by
  dsimp only [t95439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134487_ok]
  decide +kernel
def t95438 : CertTree := (.conflictDup 1 3 8 10)
theorem t95438_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,8,7,4,6] [] [] t95438 = true := by
  decide +kernel
def t95437 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95437_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,8,7,4,6] [9] [] t95437 = true := by
  decide +kernel
def t95436 : CertTree := (.conflictDup 5 7 7 10)
theorem t95436_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,9,7,4,6] [] [] t95436 = true := by
  decide +kernel
def t95435 : CertTree := (.conflictDup 4 6 7 10)
theorem t95435_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,0,7,4,6] [] [] t95435 = true := by
  decide +kernel
def t95434 : CertTree := (.conflictDup 1 3 8 10)
theorem t95434_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,0,7,4,6] [] [] t95434 = true := by
  decide +kernel
def t95433 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95433_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,0,7,4,6] [9] [] t95433 = true := by
  decide +kernel
def t95432 : CertTree := (.advance 8 10 t134486)
theorem t95432_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,9,7,4,6] [] [] t95432 = true := by
  dsimp only [t95432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134486_ok]
  decide +kernel
def t95431 : CertTree := (.conflictDup 4 6 7 10)
theorem t95431_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,0,7,4,6] [] [] t95431 = true := by
  decide +kernel
def t95430 : CertTree := (.conflictDup 1 3 8 10)
theorem t95430_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,0,7,4,6] [] [] t95430 = true := by
  decide +kernel
def t95429 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95429_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,0,7,4,6] [9] [] t95429 = true := by
  decide +kernel
def t95428 : CertTree := (.advance 8 10 t134485)
theorem t95428_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,7,8,4,6] [] [] t95428 = true := by
  dsimp only [t95428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134485_ok]
  decide +kernel
def t95427 : CertTree := (.advance 8 10 t134484)
theorem t95427_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,7,8,4,6] [] [] t95427 = true := by
  dsimp only [t95427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134484_ok]
  decide +kernel
def t95426 : CertTree := (.conflictDup 1 3 8 10)
theorem t95426_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,7,8,4,6] [] [] t95426 = true := by
  decide +kernel
def t95425 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95425_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,7,8,4,6] [9] [] t95425 = true := by
  decide +kernel
def t95424 : CertTree := (.advance 8 10 t134483)
theorem t95424_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,7,9,4,6] [] [] t95424 = true := by
  dsimp only [t95424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134483_ok]
  decide +kernel
def t95423 : CertTree := (.advance 8 10 t134482)
theorem t95423_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,7,0,4,6] [] [] t95423 = true := by
  dsimp only [t95423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134482_ok]
  decide +kernel
def t95422 : CertTree := (.conflictDup 1 3 8 10)
theorem t95422_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,7,0,4,6] [] [] t95422 = true := by
  decide +kernel
def t95421 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95421_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,7,0,4,6] [9] [] t95421 = true := by
  decide +kernel
def t95420 : CertTree := (.conflictDup 3 5 7 9)
theorem t95420_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,7,9,4,6] [] [] t95420 = true := by
  decide +kernel
def t95419 : CertTree := (.advance 8 10 t134481)
theorem t95419_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,7,0,4,6] [] [] t95419 = true := by
  dsimp only [t95419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134481_ok]
  decide +kernel
def t95418 : CertTree := (.conflictDup 1 3 8 10)
theorem t95418_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,7,0,4,6] [] [] t95418 = true := by
  decide +kernel
def t95417 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95417_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,7,0,4,6] [9] [] t95417 = true := by
  decide +kernel
def t95416 : CertTree := (.advance 8 10 t134480)
theorem t95416_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,9,8,4,6] [] [] t95416 = true := by
  dsimp only [t95416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134480_ok]
  decide +kernel
def t95415 : CertTree := (.advance 8 10 t134479)
theorem t95415_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,0,8,4,6] [] [] t95415 = true := by
  dsimp only [t95415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134479_ok]
  decide +kernel
def t95414 : CertTree := (.conflictDup 1 3 8 10)
theorem t95414_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,0,8,4,6] [] [] t95414 = true := by
  decide +kernel
def t95413 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95413_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,0,8,4,6] [9] [] t95413 = true := by
  decide +kernel
def t95412 : CertTree := (.advance 8 10 t134478)
theorem t95412_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,8,9,4,6] [] [] t95412 = true := by
  dsimp only [t95412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134478_ok]
  decide +kernel
def t95411 : CertTree := (.advance 8 10 t134477)
theorem t95411_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,8,0,4,6] [] [] t95411 = true := by
  dsimp only [t95411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134477_ok]
  decide +kernel
def t95410 : CertTree := (.conflictDup 1 3 8 10)
theorem t95410_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,8,0,4,6] [] [] t95410 = true := by
  decide +kernel
def t95409 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95409_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,8,0,4,6] [9] [] t95409 = true := by
  decide +kernel
def t95408 : CertTree := (.conflictDup 3 5 7 9)
theorem t95408_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,9,4,6] [] [] t95408 = true := by
  decide +kernel
def t95407 : CertTree := (.advance 8 10 t134476)
theorem t95407_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,9,0,4,6] [] [] t95407 = true := by
  dsimp only [t95407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134476_ok]
  decide +kernel
def t95406 : CertTree := (.conflictDup 1 3 8 10)
theorem t95406_ok : checkTreeNode 11 72 10 [2,1,9,5,8,7,0,0,4,6] [] [] t95406 = true := by
  decide +kernel
def t95405 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95405_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,0,4,6] [9] [] t95405 = true := by
  decide +kernel
def t95404 : CertTree := (.advance 8 10 t134475)
theorem t95404_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,8,9,4,6] [] [] t95404 = true := by
  dsimp only [t95404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134475_ok]
  decide +kernel
def t95403 : CertTree := (.advance 8 10 t134474)
theorem t95403_ok : checkTreeNode 11 72 10 [2,1,0,5,7,9,8,0,4,6] [] [] t95403 = true := by
  dsimp only [t95403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134474_ok]
  decide +kernel
def t95402 : CertTree := (.conflictDup 1 3 8 10)
theorem t95402_ok : checkTreeNode 11 72 10 [2,1,9,5,7,0,8,0,4,6] [] [] t95402 = true := by
  decide +kernel
def t95401 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95401_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,8,0,4,6] [9] [] t95401 = true := by
  decide +kernel
def t95400 : CertTree := (.advance 8 10 t134473)
theorem t95400_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,9,4,6] [] [] t95400 = true := by
  dsimp only [t95400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134473_ok]
  decide +kernel
def t95399 : CertTree := (.advance 8 10 t134472)
theorem t95399_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,9,0,4,6] [] [] t95399 = true := by
  dsimp only [t95399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134472_ok]
  decide +kernel
def t95398 : CertTree := (.conflictDup 1 3 8 10)
theorem t95398_ok : checkTreeNode 11 72 10 [2,1,9,5,7,8,0,0,4,6] [] [] t95398 = true := by
  decide +kernel
def t95397 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95397_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,0,4,6] [9] [] t95397 = true := by
  decide +kernel
def t58225 : CertTree := (.branch false t95478 [(2,t95479),(3,t95480),(5,t95481)])
theorem t58225_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,8,4,7] [] [] t58225 = true := by
  dsimp only [t58225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95478_ok,t95479_ok,t95480_ok,t95481_ok]
  decide +kernel
def t58224 : CertTree := (.branch false t95474 [(2,t95475),(3,t95476),(7,t95477)])
theorem t58224_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,6,0,4,7] [] [] t58224 = true := by
  dsimp only [t58224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95474_ok,t95475_ok,t95476_ok,t95477_ok]
  decide +kernel
def t58223 : CertTree := (.branch false t95470 [(2,t95471),(5,t95472),(7,t95473)])
theorem t58223_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,6,0,4,7] [] [] t58223 = true := by
  dsimp only [t58223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95470_ok,t95471_ok,t95472_ok,t95473_ok]
  decide +kernel
def t58222 : CertTree := (.conflictDup 0 3 8 10)
theorem t58222_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,6,0,4,7] [] [] t58222 = true := by
  decide +kernel
def t58221 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58221_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,0,4,7] [8] [] t58221 = true := by
  decide +kernel
def t58220 : CertTree := (.branch false t95466 [(2,t95467),(3,t95468),(5,t95469)])
theorem t58220_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,7,4,8] [] [] t58220 = true := by
  dsimp only [t58220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95466_ok,t95467_ok,t95468_ok,t95469_ok]
  decide +kernel
def t58219 : CertTree := (.conflictDup 4 6 6 8)
theorem t58219_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,6,7,4,0] [] [] t58219 = true := by
  decide +kernel
def t58218 : CertTree := (.conflictDup 3 5 6 8)
theorem t58218_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,6,7,4,0] [] [] t58218 = true := by
  decide +kernel
def t58217 : CertTree := (.conflictDup 0 3 7 9)
theorem t58217_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,6,7,4,0] [] [] t58217 = true := by
  decide +kernel
def t58216 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t58216_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,7,4,0] [8] [] t58216 = true := by
  decide +kernel
def t58215 : CertTree := (.conflictDup 4 6 8 10)
theorem t58215_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,6,0,4,8] [] [] t58215 = true := by
  decide +kernel
def t58214 : CertTree := (.conflictDup 4 6 7 9)
theorem t58214_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,6,8,4,0] [] [] t58214 = true := by
  decide +kernel
def t58213 : CertTree := (.conflictDup 3 5 5 7)
theorem t58213_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,6,0,4,0] [] [] t58213 = true := by
  decide +kernel
def t58212 : CertTree := (.dual 10000 [(357,p 0xa94a495290712830941478c41862083102),(1072,p 0x2a52924c841c2908),(3214,p 0xa94a4884202108)] [])
theorem t58212_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,6,0,4,0] [] [] t58212 = true := by
  decide +kernel
def t58211 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58211_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,6,0,4,0] [8] [] t58211 = true := by
  decide +kernel
def t58210 : CertTree := (.conflictDup 3 5 8 10)
theorem t58210_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,6,0,4,8] [] [] t58210 = true := by
  decide +kernel
def t58209 : CertTree := (.conflictDup 3 5 7 9)
theorem t58209_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,6,8,4,0] [] [] t58209 = true := by
  decide +kernel
def t58208 : CertTree := (.branch false t95462 [(2,t95463),(7,t95464),(9,t95465)])
theorem t58208_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,6,0,4,0] [] [] t58208 = true := by
  dsimp only [t58208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95462_ok,t95463_ok,t95464_ok,t95465_ok]
  decide +kernel
def t58207 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58207_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,6,0,4,0] [] [] t58207 = true := by
  decide +kernel
def t58206 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58206_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,6,0,4,0] [8] [] t58206 = true := by
  decide +kernel
def t58205 : CertTree := (.branch false t95457 [(3,t95458),(5,t95459),(7,t95460),(9,t95461)])
theorem t58205_ok : checkTreeNode 11 72 9 [2,1,7,0,5,0,6,0,4,0] [] [] t58205 = true := by
  dsimp only [t58205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95457_ok,t95458_ok,t95459_ok,t95460_ok,t95461_ok]
  decide +kernel
def t58204 : CertTree := (.branch false t95453 [(2,t95454),(3,t95455),(7,t95456)])
theorem t58204_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,7,0,4,8] [] [] t58204 = true := by
  dsimp only [t58204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95453_ok,t95454_ok,t95455_ok,t95456_ok]
  decide +kernel
def t58203 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58203_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,7,8,4,0] [] [] t58203 = true := by
  decide +kernel
def t58202 : CertTree := (.conflictDup 3 5 5 7)
theorem t58202_ok : checkTreeNode 11 72 9 [2,1,0,8,5,6,7,0,4,0] [] [] t58202 = true := by
  decide +kernel
def t58201 : CertTree := (.conflictDup 0 3 4 6)
theorem t58201_ok : checkTreeNode 11 72 9 [2,1,8,0,5,6,7,0,4,0] [] [] t58201 = true := by
  decide +kernel
def t58200 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58200_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,7,0,4,0] [8] [] t58200 = true := by
  decide +kernel
def t58199 : CertTree := (.conflictDup 3 5 8 10)
theorem t58199_ok : checkTreeNode 11 72 9 [2,1,0,7,5,6,0,0,4,8] [] [] t58199 = true := by
  decide +kernel
def t58198 : CertTree := (.conflictDup 3 5 7 9)
theorem t58198_ok : checkTreeNode 11 72 9 [2,1,0,7,5,6,0,8,4,0] [] [] t58198 = true := by
  decide +kernel
def t58197 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t58197_ok : checkTreeNode 11 72 9 [2,1,0,7,5,6,8,0,4,0] [] [] t58197 = true := by
  decide +kernel
def t58196 : CertTree := (.conflictDup 0 3 4 6)
theorem t58196_ok : checkTreeNode 11 72 9 [2,1,8,7,5,6,0,0,4,0] [] [] t58196 = true := by
  decide +kernel
def t58195 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t58195_ok : checkTreeNode 11 72 9 [2,1,0,7,5,6,0,0,4,0] [8] [] t58195 = true := by
  decide +kernel
def t58194 : CertTree := (.branch false t95449 [(2,t95450),(5,t95451),(7,t95452)])
theorem t58194_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,7,0,4,8] [] [] t58194 = true := by
  dsimp only [t58194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95449_ok,t95450_ok,t95451_ok,t95452_ok]
  decide +kernel
def t58193 : CertTree := (.branch false t95445 [(2,t95446),(5,t95447),(9,t95448)])
theorem t58193_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,7,8,4,0] [] [] t58193 = true := by
  dsimp only [t58193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95445_ok,t95446_ok,t95447_ok,t95448_ok]
  decide +kernel
def t58192 : CertTree := (.branch false t95441 [(2,t95442),(7,t95443),(9,t95444)])
theorem t58192_ok : checkTreeNode 11 72 9 [2,1,0,6,5,8,7,0,4,0] [] [] t58192 = true := by
  dsimp only [t58192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95441_ok,t95442_ok,t95443_ok,t95444_ok]
  decide +kernel
def t58191 : CertTree := (.conflictDup 0 3 3 5)
theorem t58191_ok : checkTreeNode 11 72 9 [2,1,8,6,5,0,7,0,4,0] [] [] t58191 = true := by
  decide +kernel
def t58190 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58190_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,7,0,4,0] [8] [] t58190 = true := by
  decide +kernel
def t58189 : CertTree := (.conflictDup 4 6 8 10)
theorem t58189_ok : checkTreeNode 11 72 9 [2,1,0,6,5,7,0,0,4,8] [] [] t58189 = true := by
  decide +kernel
def t58188 : CertTree := (.conflictDup 4 6 7 9)
theorem t58188_ok : checkTreeNode 11 72 9 [2,1,0,6,5,7,0,8,4,0] [] [] t58188 = true := by
  decide +kernel
def t58187 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t58187_ok : checkTreeNode 11 72 9 [2,1,0,6,5,7,8,0,4,0] [] [] t58187 = true := by
  decide +kernel
def t58186 : CertTree := (.conflictDup 0 3 3 5)
theorem t58186_ok : checkTreeNode 11 72 9 [2,1,8,6,5,7,0,0,4,0] [] [] t58186 = true := by
  decide +kernel
def t58185 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t58185_ok : checkTreeNode 11 72 9 [2,1,0,6,5,7,0,0,4,0] [8] [] t58185 = true := by
  decide +kernel
def t58184 : CertTree := (.branch false t95437 [(2,t95438),(4,t95439),(5,t95440)])
theorem t58184_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,8,7,4,6] [] [] t58184 = true := by
  dsimp only [t58184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95437_ok,t95438_ok,t95439_ok,t95440_ok]
  decide +kernel
def t58183 : CertTree := (.branch false t95433 [(2,t95434),(4,t95435),(6,t95436)])
theorem t58183_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,0,7,4,6] [] [] t58183 = true := by
  dsimp only [t58183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95433_ok,t95434_ok,t95435_ok,t95436_ok]
  decide +kernel
def t58182 : CertTree := (.branch false t95429 [(2,t95430),(5,t95431),(6,t95432)])
theorem t58182_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,0,7,4,6] [] [] t58182 = true := by
  dsimp only [t58182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95429_ok,t95430_ok,t95431_ok,t95432_ok]
  decide +kernel
def t58181 : CertTree := (.conflictDup 0 3 7 9)
theorem t58181_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,0,7,4,6] [] [] t58181 = true := by
  decide +kernel
def t58180 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58180_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,0,7,4,6] [8] [] t58180 = true := by
  decide +kernel
def t58179 : CertTree := (.branch false t95425 [(2,t95426),(4,t95427),(5,t95428)])
theorem t58179_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,8,4,6] [] [] t58179 = true := by
  dsimp only [t58179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95425_ok,t95426_ok,t95427_ok,t95428_ok]
  decide +kernel
def t58178 : CertTree := (.branch false t95421 [(2,t95422),(4,t95423),(7,t95424)])
theorem t58178_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,7,0,4,6] [] [] t58178 = true := by
  dsimp only [t58178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95421_ok,t95422_ok,t95423_ok,t95424_ok]
  decide +kernel
def t58177 : CertTree := (.branch false t95417 [(2,t95418),(5,t95419),(7,t95420)])
theorem t58177_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,7,0,4,6] [] [] t58177 = true := by
  dsimp only [t58177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95417_ok,t95418_ok,t95419_ok,t95420_ok]
  decide +kernel
def t58176 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t58176_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,7,0,4,6] [] [] t58176 = true := by
  decide +kernel
def t58175 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t58175_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,0,4,6] [8] [] t58175 = true := by
  decide +kernel
def t58174 : CertTree := (.branch false t95413 [(2,t95414),(4,t95415),(6,t95416)])
theorem t58174_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,8,4,6] [] [] t58174 = true := by
  dsimp only [t58174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95413_ok,t95414_ok,t95415_ok,t95416_ok]
  decide +kernel
def t58173 : CertTree := (.branch false t95409 [(2,t95410),(4,t95411),(7,t95412)])
theorem t58173_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,8,0,4,6] [] [] t58173 = true := by
  dsimp only [t58173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95409_ok,t95410_ok,t95411_ok,t95412_ok]
  decide +kernel
def t58172 : CertTree := (.branch false t95405 [(2,t95406),(6,t95407),(7,t95408)])
theorem t58172_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,0,0,4,6] [] [] t58172 = true := by
  dsimp only [t58172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95405_ok,t95406_ok,t95407_ok,t95408_ok]
  decide +kernel
def t58171 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t58171_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,0,0,4,6] [] [] t58171 = true := by
  decide +kernel
def t58170 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t58170_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,0,4,6] [8] [] t58170 = true := by
  decide +kernel
def t58169 : CertTree := (.conflictDup 3 5 7 9)
theorem t58169_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,8,4,6] [] [] t58169 = true := by
  decide +kernel
def t58168 : CertTree := (.branch false t95401 [(2,t95402),(5,t95403),(7,t95404)])
theorem t58168_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,8,0,4,6] [] [] t58168 = true := by
  dsimp only [t58168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95401_ok,t95402_ok,t95403_ok,t95404_ok]
  decide +kernel
def t58167 : CertTree := (.branch false t95397 [(2,t95398),(6,t95399),(7,t95400)])
theorem t58167_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,0,0,4,6] [] [] t58167 = true := by
  dsimp only [t58167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95397_ok,t95398_ok,t95399_ok,t95400_ok]
  decide +kernel
def t58166 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t58166_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,0,0,4,6] [] [] t58166 = true := by
  decide +kernel
def t58165 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t58165_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,0,4,6] [8] [] t58165 = true := by
  decide +kernel
def t29789 : CertTree := (.branch false t58221 [(2,t58222),(3,t58223),(5,t58224),(7,t58225)])
theorem t29789_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,0,4,7] [] [] t29789 = true := by
  dsimp only [t29789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58221_ok,t58222_ok,t58223_ok,t58224_ok,t58225_ok]
  decide +kernel
def t29788 : CertTree := (.branch false t58216 [(2,t58217),(3,t58218),(5,t58219),(9,t58220)])
theorem t29788_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,7,4,0] [] [] t29788 = true := by
  dsimp only [t29788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58216_ok,t58217_ok,t58218_ok,t58219_ok,t58220_ok]
  decide +kernel
def t29787 : CertTree := (.branch false t58211 [(2,t58212),(3,t58213),(7,t58214),(9,t58215)])
theorem t29787_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,6,0,4,0] [] [] t29787 = true := by
  dsimp only [t29787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58211_ok,t58212_ok,t58213_ok,t58214_ok,t58215_ok]
  decide +kernel
def t29786 : CertTree := (.branch false t58206 [(2,t58207),(5,t58208),(7,t58209),(9,t58210)])
theorem t29786_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,6,0,4,0] [] [] t29786 = true := by
  dsimp only [t29786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58206_ok,t58207_ok,t58208_ok,t58209_ok,t58210_ok]
  decide +kernel
def t29785 : CertTree := (.advance 1 3 t58205)
theorem t29785_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,6,0,4,0] [] [] t29785 = true := by
  dsimp only [t29785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58205_ok]
  decide +kernel
def t29784 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t29784_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,0,4,0] [7] [] t29784 = true := by
  decide +kernel
def t29783 : CertTree := (.conflictDup 4 6 8 10)
theorem t29783_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,0,4,7] [] [] t29783 = true := by
  decide +kernel
def t29782 : CertTree := (.conflictDup 4 6 7 9)
theorem t29782_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,7,4,0] [] [] t29782 = true := by
  decide +kernel
def t29781 : CertTree := (.branch false t58200 [(2,t58201),(3,t58202),(7,t58203),(9,t58204)])
theorem t29781_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,7,0,4,0] [] [] t29781 = true := by
  dsimp only [t29781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58200_ok,t58201_ok,t58202_ok,t58203_ok,t58204_ok]
  decide +kernel
def t29780 : CertTree := (.branch false t58195 [(2,t58196),(6,t58197),(7,t58198),(9,t58199)])
theorem t29780_ok : checkTreeNode 11 72 8 [2,1,0,7,5,6,0,0,4,0] [] [] t29780 = true := by
  dsimp only [t29780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58195_ok,t58196_ok,t58197_ok,t58198_ok,t58199_ok]
  decide +kernel
def t29779 : CertTree := (.dual 10002 [(244,p 0x1529492a992730739478c41862083102),(732,p 0x2a52924cf1ce61a2106),(2683,p 0xa94a4933c73982108),(731,p 0x2a52924c739c2108),(488,p 0xa94a48739c2108)] [])
theorem t29779_ok : checkTreeNode 11 72 8 [2,1,7,0,5,6,0,0,4,0] [] [] t29779 = true := by
  decide +kernel
def t29778 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t29778_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,0,4,0] [7] [] t29778 = true := by
  decide +kernel
def t29777 : CertTree := (.conflictDup 3 5 8 10)
theorem t29777_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,0,4,7] [] [] t29777 = true := by
  decide +kernel
def t29776 : CertTree := (.conflictDup 3 5 7 9)
theorem t29776_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,7,4,0] [] [] t29776 = true := by
  decide +kernel
def t29775 : CertTree := (.branch false t58190 [(2,t58191),(5,t58192),(7,t58193),(9,t58194)])
theorem t29775_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,7,0,4,0] [] [] t29775 = true := by
  dsimp only [t29775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58190_ok,t58191_ok,t58192_ok,t58193_ok,t58194_ok]
  decide +kernel
def t29774 : CertTree := (.branch false t58185 [(2,t58186),(6,t58187),(7,t58188),(9,t58189)])
theorem t29774_ok : checkTreeNode 11 72 8 [2,1,0,6,5,7,0,0,4,0] [] [] t29774 = true := by
  dsimp only [t29774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58185_ok,t58186_ok,t58187_ok,t58188_ok,t58189_ok]
  decide +kernel
def t29773 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t29773_ok : checkTreeNode 11 72 8 [2,1,7,6,5,0,0,0,4,0] [] [] t29773 = true := by
  decide +kernel
def t29772 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t29772_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,0,4,0] [7] [] t29772 = true := by
  decide +kernel
def t29771 : CertTree := (.branch false t58180 [(2,t58181),(4,t58182),(5,t58183),(6,t58184)])
theorem t29771_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,7,4,6] [] [] t29771 = true := by
  dsimp only [t29771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58180_ok,t58181_ok,t58182_ok,t58183_ok,t58184_ok]
  decide +kernel
def t29770 : CertTree := (.branch false t58175 [(2,t58176),(4,t58177),(5,t58178),(7,t58179)])
theorem t29770_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,7,0,4,6] [] [] t29770 = true := by
  dsimp only [t29770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58175_ok,t58176_ok,t58177_ok,t58178_ok,t58179_ok]
  decide +kernel
def t29769 : CertTree := (.branch false t58170 [(2,t58171),(4,t58172),(6,t58173),(7,t58174)])
theorem t29769_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,0,0,4,6] [] [] t29769 = true := by
  dsimp only [t29769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58170_ok,t58171_ok,t58172_ok,t58173_ok,t58174_ok]
  decide +kernel
def t29768 : CertTree := (.branch false t58165 [(2,t58166),(5,t58167),(6,t58168),(7,t58169)])
theorem t29768_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,0,0,4,6] [] [] t29768 = true := by
  dsimp only [t29768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58165_ok,t58166_ok,t58167_ok,t58168_ok,t58169_ok]
  decide +kernel
def t29767 : CertTree := (.conflictDup 0 3 8 10)
theorem t29767_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,0,0,4,6] [] [] t29767 = true := by
  decide +kernel
def t29766 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t29766_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,0,4,6] [7] [] t29766 = true := by
  decide +kernel
def t12309 : CertTree := (.branch false t29784 [(2,t29785),(3,t29786),(5,t29787),(7,t29788),(9,t29789)])
theorem t12309_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,6,0,4,0] [] [] t12309 = true := by
  dsimp only [t12309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29784_ok,t29785_ok,t29786_ok,t29787_ok,t29788_ok,t29789_ok]
  decide +kernel
def t12308 : CertTree := (.branch false t29778 [(2,t29779),(3,t29780),(6,t29781),(7,t29782),(9,t29783)])
theorem t12308_ok : checkTreeNode 11 72 7 [2,1,0,0,5,6,0,0,4,0] [] [] t12308 = true := by
  dsimp only [t12308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29778_ok,t29779_ok,t29780_ok,t29781_ok,t29782_ok,t29783_ok]
  decide +kernel
def t12307 : CertTree := (.branch false t29772 [(2,t29773),(5,t29774),(6,t29775),(7,t29776),(9,t29777)])
theorem t12307_ok : checkTreeNode 11 72 7 [2,1,0,6,5,0,0,0,4,0] [] [] t12307 = true := by
  dsimp only [t12307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29772_ok,t29773_ok,t29774_ok,t29775_ok,t29776_ok,t29777_ok]
  decide +kernel
def t12306 : CertTree := (.dual 10000 [(1111,p 0x2a529255344731468a41852082902),(3333,p 0xa52889e318c),(3334,p 0x5294)] [])
theorem t12306_ok : checkTreeNode 11 72 7 [2,1,6,0,5,0,0,0,4,0] [] [] t12306 = true := by
  decide +kernel
def t12305 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t12305_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,0,4,0] [6] [] t12305 = true := by
  decide +kernel
def t12304 : CertTree := (.branch false t29766 [(2,t29767),(4,t29768),(5,t29769),(6,t29770),(7,t29771)])
theorem t12304_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,0,4,6] [] [] t12304 = true := by
  dsimp only [t12304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29766_ok,t29767_ok,t29768_ok,t29769_ok,t29770_ok,t29771_ok]
  decide +kernel
end Pure11L72
