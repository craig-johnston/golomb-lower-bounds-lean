import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227610 : CertTree := (.conflictDup 2 4 7 10)
theorem t227610_ok : checkTreeNode 11 72 16 [5,1,13,9,2,10,8,15,4,3] [] [] t227610 = true := by
  decide +kernel
def t227609 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227609_ok : checkTreeNode 11 72 16 [5,1,13,9,2,10,8,0,4,3] [15] [] t227609 = true := by
  decide +kernel
def t227608 : CertTree := (.conflictDup 1 3 7 10)
theorem t227608_ok : checkTreeNode 11 72 16 [5,1,15,12,2,8,11,9,4,3] [] [] t227608 = true := by
  decide +kernel
def t227607 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t227607_ok : checkTreeNode 11 72 16 [5,1,0,12,2,8,11,9,4,3] [15] [] t227607 = true := by
  decide +kernel
def t227606 : CertTree := (.conflictDup 1 3 7 10)
theorem t227606_ok : checkTreeNode 11 72 16 [5,1,15,8,2,12,11,9,4,3] [] [] t227606 = true := by
  decide +kernel
def t227605 : CertTree := (.dual 7 [(1,p 0x2c518818c2)] [])
theorem t227605_ok : checkTreeNode 11 72 16 [5,1,0,8,2,12,11,9,4,3] [15] [] t227605 = true := by
  decide +kernel
def t227604 : CertTree := (.conflictDup 0 4 6 10)
theorem t227604_ok : checkTreeNode 11 72 16 [5,1,8,15,2,11,10,12,4,3] [] [] t227604 = true := by
  decide +kernel
def t227603 : CertTree := (.dual 1 [] [])
theorem t227603_ok : checkTreeNode 11 72 16 [5,1,8,0,2,11,10,12,4,3] [15] [] t227603 = true := by
  decide +kernel
def t224157 : CertTree := (.branch false t227609 [(7,t227610)])
theorem t224157_ok : checkTreeNode 11 72 15 [5,1,13,9,2,10,8,0,4,3] [] [] t224157 = true := by
  dsimp only [t224157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227609_ok,t227610_ok]
  decide +kernel
def t224156 : CertTree := (.branch false t227607 [(2,t227608)])
theorem t224156_ok : checkTreeNode 11 72 15 [5,1,0,12,2,8,11,9,4,3] [] [] t224156 = true := by
  dsimp only [t224156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227607_ok,t227608_ok]
  decide +kernel
def t224155 : CertTree := (.branch false t227605 [(2,t227606)])
theorem t224155_ok : checkTreeNode 11 72 15 [5,1,0,8,2,12,11,9,4,3] [] [] t224155 = true := by
  dsimp only [t224155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227605_ok,t227606_ok]
  decide +kernel
def t224154 : CertTree := (.conflictDup 0 3 7 10)
theorem t224154_ok : checkTreeNode 11 72 15 [5,1,14,8,2,9,12,13,4,3] [] [] t224154 = true := by
  decide +kernel
def t224153 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224153_ok : checkTreeNode 11 72 15 [5,1,0,8,2,9,12,13,4,3] [14] [] t224153 = true := by
  decide +kernel
def t224152 : CertTree := (.branch false t227603 [(3,t227604)])
theorem t224152_ok : checkTreeNode 11 72 15 [5,1,8,0,2,11,10,12,4,3] [] [] t224152 = true := by
  dsimp only [t224152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227603_ok,t227604_ok]
  decide +kernel
def t216013 : CertTree := (.conflictDup 3 5 7 10)
theorem t216013_ok : checkTreeNode 11 72 14 [5,1,0,13,2,9,10,8,4,3] [] [] t216013 = true := by
  decide +kernel
def t216012 : CertTree := (.conflictDup 0 3 5 7)
theorem t216012_ok : checkTreeNode 11 72 14 [5,1,13,0,2,9,10,8,4,3] [] [] t216012 = true := by
  decide +kernel
def t216011 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216011_ok : checkTreeNode 11 72 14 [5,1,0,0,2,9,10,8,4,3] [13] [] t216011 = true := by
  decide +kernel
def t216010 : CertTree := (.conflictDup 4 6 7 10)
theorem t216010_ok : checkTreeNode 11 72 14 [5,1,0,9,2,13,10,8,4,3] [] [] t216010 = true := by
  decide +kernel
def t216009 : CertTree := (.conflictDup 1 5 6 10)
theorem t216009_ok : checkTreeNode 11 72 14 [5,1,13,9,2,0,10,8,4,3] [] [] t216009 = true := by
  decide +kernel
def t216008 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t216008_ok : checkTreeNode 11 72 14 [5,1,0,9,2,0,10,8,4,3] [13] [] t216008 = true := by
  decide +kernel
def t216007 : CertTree := (.conflictDup 5 7 7 9)
theorem t216007_ok : checkTreeNode 11 72 14 [5,1,0,10,2,9,8,13,4,3] [] [] t216007 = true := by
  decide +kernel
def t216006 : CertTree := (.conflictDup 0 3 4 7)
theorem t216006_ok : checkTreeNode 11 72 14 [5,1,13,10,2,9,8,0,4,3] [] [] t216006 = true := by
  decide +kernel
def t216005 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t216005_ok : checkTreeNode 11 72 14 [5,1,0,10,2,9,8,0,4,3] [13] [] t216005 = true := by
  decide +kernel
def t216004 : CertTree := (.conflictDup 4 7 7 10)
theorem t216004_ok : checkTreeNode 11 72 14 [5,1,0,9,2,10,8,13,4,3] [] [] t216004 = true := by
  decide +kernel
def t216003 : CertTree := (.advance 1 3 t224157)
theorem t216003_ok : checkTreeNode 11 72 14 [5,1,13,9,2,10,8,0,4,3] [] [] t216003 = true := by
  dsimp only [t216003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224157_ok]
  decide +kernel
def t216002 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t216002_ok : checkTreeNode 11 72 14 [5,1,0,9,2,10,8,0,4,3] [13] [] t216002 = true := by
  decide +kernel
def t216001 : CertTree := (.advance 3 5 t224156)
theorem t216001_ok : checkTreeNode 11 72 14 [5,1,0,12,2,8,11,9,4,3] [] [] t216001 = true := by
  dsimp only [t216001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224156_ok]
  decide +kernel
def t216000 : CertTree := (.conflictDup 2 5 6 10)
theorem t216000_ok : checkTreeNode 11 72 14 [5,1,13,12,2,8,9,11,4,3] [] [] t216000 = true := by
  decide +kernel
def t215999 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215999_ok : checkTreeNode 11 72 14 [5,1,0,12,2,8,9,11,4,3] [13] [] t215999 = true := by
  decide +kernel
def t215998 : CertTree := (.conflictDup 5 7 7 10)
theorem t215998_ok : checkTreeNode 11 72 14 [5,1,0,9,2,8,12,13,4,3] [] [] t215998 = true := by
  decide +kernel
def t215997 : CertTree := (.conflictDup 2 4 4 7)
theorem t215997_ok : checkTreeNode 11 72 14 [5,1,13,9,2,8,12,0,4,3] [] [] t215997 = true := by
  decide +kernel
def t215996 : CertTree := (.dual 1 [] [])
theorem t215996_ok : checkTreeNode 11 72 14 [5,1,0,9,2,8,12,0,4,3] [13] [] t215996 = true := by
  decide +kernel
def t215995 : CertTree := (.advance 4 6 t224155)
theorem t215995_ok : checkTreeNode 11 72 14 [5,1,0,8,2,12,11,9,4,3] [] [] t215995 = true := by
  dsimp only [t215995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224155_ok]
  decide +kernel
def t215994 : CertTree := (.conflictDup 0 4 6 10)
theorem t215994_ok : checkTreeNode 11 72 14 [5,1,13,8,2,12,9,11,4,3] [] [] t215994 = true := by
  decide +kernel
def t215993 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t215993_ok : checkTreeNode 11 72 14 [5,1,0,8,2,12,9,11,4,3] [13] [] t215993 = true := by
  decide +kernel
def t215992 : CertTree := (.branch false t224153 [(2,t224154)])
theorem t215992_ok : checkTreeNode 11 72 14 [5,1,0,8,2,9,12,13,4,3] [] [] t215992 = true := by
  dsimp only [t215992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224153_ok,t224154_ok]
  decide +kernel
def t215991 : CertTree := (.conflictDup 2 4 5 7)
theorem t215991_ok : checkTreeNode 11 72 14 [5,1,13,8,2,9,12,0,4,3] [] [] t215991 = true := by
  decide +kernel
def t215990 : CertTree := (.dual 1 [] [])
theorem t215990_ok : checkTreeNode 11 72 14 [5,1,0,8,2,9,12,0,4,3] [13] [] t215990 = true := by
  decide +kernel
def t215989 : CertTree := (.advance 0 3 t224152)
theorem t215989_ok : checkTreeNode 11 72 14 [5,1,8,0,2,11,10,12,4,3] [] [] t215989 = true := by
  dsimp only [t215989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224152_ok]
  decide +kernel
def t199487 : CertTree := (.branch false t216011 [(2,t216012),(3,t216013)])
theorem t199487_ok : checkTreeNode 11 72 13 [5,1,0,0,2,9,10,8,4,3] [] [] t199487 = true := by
  dsimp only [t199487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216011_ok,t216012_ok,t216013_ok]
  decide +kernel
def t199486 : CertTree := (.branch false t216008 [(2,t216009),(5,t216010)])
theorem t199486_ok : checkTreeNode 11 72 13 [5,1,0,9,2,0,10,8,4,3] [] [] t199486 = true := by
  dsimp only [t199486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216008_ok,t216009_ok,t216010_ok]
  decide +kernel
def t199485 : CertTree := (.branch false t216005 [(2,t216006),(7,t216007)])
theorem t199485_ok : checkTreeNode 11 72 13 [5,1,0,10,2,9,8,0,4,3] [] [] t199485 = true := by
  dsimp only [t199485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216005_ok,t216006_ok,t216007_ok]
  decide +kernel
def t199484 : CertTree := (.conflictDup 4 6 7 9)
theorem t199484_ok : checkTreeNode 11 72 13 [5,1,0,9,2,12,8,10,4,3] [] [] t199484 = true := by
  decide +kernel
def t199483 : CertTree := (.conflictDup 1 4 6 9)
theorem t199483_ok : checkTreeNode 11 72 13 [5,1,12,9,2,0,8,10,4,3] [] [] t199483 = true := by
  decide +kernel
def t199482 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t199482_ok : checkTreeNode 11 72 13 [5,1,0,9,2,0,8,10,4,3] [12] [] t199482 = true := by
  decide +kernel
def t199481 : CertTree := (.branch false t216002 [(2,t216003),(7,t216004)])
theorem t199481_ok : checkTreeNode 11 72 13 [5,1,0,9,2,10,8,0,4,3] [] [] t199481 = true := by
  dsimp only [t199481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216002_ok,t216003_ok,t216004_ok]
  decide +kernel
def t199480 : CertTree := (.conflictDup 5 7 7 10)
theorem t199480_ok : checkTreeNode 11 72 13 [5,1,9,0,2,11,8,12,4,3] [] [] t199480 = true := by
  decide +kernel
def t199479 : CertTree := (.conflictDup 2 4 4 7)
theorem t199479_ok : checkTreeNode 11 72 13 [5,1,9,12,2,11,8,0,4,3] [] [] t199479 = true := by
  decide +kernel
def t199478 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t199478_ok : checkTreeNode 11 72 13 [5,1,9,0,2,11,8,0,4,3] [12] [] t199478 = true := by
  decide +kernel
def t199477 : CertTree := (.conflictDup 2 4 6 8)
theorem t199477_ok : checkTreeNode 11 72 13 [5,1,9,11,2,0,8,12,4,3] [] [] t199477 = true := by
  decide +kernel
def t199476 : CertTree := (.conflictDup 2 4 5 7)
theorem t199476_ok : checkTreeNode 11 72 13 [5,1,9,11,2,12,8,0,4,3] [] [] t199476 = true := by
  decide +kernel
def t199475 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199475_ok : checkTreeNode 11 72 13 [5,1,9,11,2,0,8,0,4,3] [12] [] t199475 = true := by
  decide +kernel
def t199474 : CertTree := (.advance 7 9 t216001)
theorem t199474_ok : checkTreeNode 11 72 13 [5,1,0,12,2,8,11,9,4,3] [] [] t199474 = true := by
  dsimp only [t199474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216001_ok]
  decide +kernel
def t199473 : CertTree := (.conflictDup 1 3 7 9)
theorem t199473_ok : checkTreeNode 11 72 13 [5,1,12,0,2,8,11,9,4,3] [] [] t199473 = true := by
  decide +kernel
def t199472 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199472_ok : checkTreeNode 11 72 13 [5,1,0,0,2,8,11,9,4,3] [12] [] t199472 = true := by
  decide +kernel
def t199471 : CertTree := (.branch false t215999 [(2,t216000)])
theorem t199471_ok : checkTreeNode 11 72 13 [5,1,0,12,2,8,9,11,4,3] [] [] t199471 = true := by
  dsimp only [t199471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215999_ok,t216000_ok]
  decide +kernel
def t199470 : CertTree := (.conflictDup 0 3 7 10)
theorem t199470_ok : checkTreeNode 11 72 13 [5,1,12,0,2,8,9,11,4,3] [] [] t199470 = true := by
  decide +kernel
def t199469 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199469_ok : checkTreeNode 11 72 13 [5,1,0,0,2,8,9,11,4,3] [12] [] t199469 = true := by
  decide +kernel
def t199468 : CertTree := (.conflictDup 4 7 7 10)
theorem t199468_ok : checkTreeNode 11 72 13 [5,1,0,11,2,8,9,12,4,3] [] [] t199468 = true := by
  decide +kernel
def t199467 : CertTree := (.conflictDup 1 3 3 5)
theorem t199467_ok : checkTreeNode 11 72 13 [5,1,12,11,2,8,9,0,4,3] [] [] t199467 = true := by
  decide +kernel
def t199466 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t199466_ok : checkTreeNode 11 72 13 [5,1,0,11,2,8,9,0,4,3] [12] [] t199466 = true := by
  decide +kernel
def t199465 : CertTree := (.conflictDup 3 6 7 10)
theorem t199465_ok : checkTreeNode 11 72 13 [5,1,0,9,2,8,0,12,4,3] [] [] t199465 = true := by
  decide +kernel
def t199464 : CertTree := (.branch false t215996 [(2,t215997),(7,t215998)])
theorem t199464_ok : checkTreeNode 11 72 13 [5,1,0,9,2,8,12,0,4,3] [] [] t199464 = true := by
  dsimp only [t199464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215996_ok,t215997_ok,t215998_ok]
  decide +kernel
def t199463 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t199463_ok : checkTreeNode 11 72 13 [5,1,12,9,2,8,0,0,4,3] [] [] t199463 = true := by
  decide +kernel
def t199462 : CertTree := (.dual 2 [(1,p 0x4c739c18c6)] [])
theorem t199462_ok : checkTreeNode 11 72 13 [5,1,0,9,2,8,0,0,4,3] [12] [] t199462 = true := by
  decide +kernel
def t199461 : CertTree := (.advance 7 9 t215995)
theorem t199461_ok : checkTreeNode 11 72 13 [5,1,0,8,2,12,11,9,4,3] [] [] t199461 = true := by
  dsimp only [t199461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215995_ok]
  decide +kernel
def t199460 : CertTree := (.conflictDup 1 3 7 9)
theorem t199460_ok : checkTreeNode 11 72 13 [5,1,12,8,2,0,11,9,4,3] [] [] t199460 = true := by
  decide +kernel
def t199459 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t199459_ok : checkTreeNode 11 72 13 [5,1,0,8,2,0,11,9,4,3] [12] [] t199459 = true := by
  decide +kernel
def t199458 : CertTree := (.branch false t215993 [(2,t215994)])
theorem t199458_ok : checkTreeNode 11 72 13 [5,1,0,8,2,12,9,11,4,3] [] [] t199458 = true := by
  dsimp only [t199458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215993_ok,t215994_ok]
  decide +kernel
def t199457 : CertTree := (.conflictDup 0 3 7 10)
theorem t199457_ok : checkTreeNode 11 72 13 [5,1,12,8,2,0,9,11,4,3] [] [] t199457 = true := by
  decide +kernel
def t199456 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t199456_ok : checkTreeNode 11 72 13 [5,1,0,8,2,0,9,11,4,3] [12] [] t199456 = true := by
  decide +kernel
def t199455 : CertTree := (.conflictDup 3 6 6 8)
theorem t199455_ok : checkTreeNode 11 72 13 [5,1,0,8,2,11,9,12,4,3] [] [] t199455 = true := by
  decide +kernel
def t199454 : CertTree := (.conflictDup 2 4 5 7)
theorem t199454_ok : checkTreeNode 11 72 13 [5,1,12,8,2,11,9,0,4,3] [] [] t199454 = true := by
  decide +kernel
def t199453 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t199453_ok : checkTreeNode 11 72 13 [5,1,0,8,2,11,9,0,4,3] [12] [] t199453 = true := by
  decide +kernel
def t199452 : CertTree := (.conflictDup 3 6 7 10)
theorem t199452_ok : checkTreeNode 11 72 13 [5,1,0,8,2,9,0,12,4,3] [] [] t199452 = true := by
  decide +kernel
def t199451 : CertTree := (.branch false t215990 [(2,t215991),(7,t215992)])
theorem t199451_ok : checkTreeNode 11 72 13 [5,1,0,8,2,9,12,0,4,3] [] [] t199451 = true := by
  dsimp only [t199451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215990_ok,t215991_ok,t215992_ok]
  decide +kernel
def t199450 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t199450_ok : checkTreeNode 11 72 13 [5,1,12,8,2,9,0,0,4,3] [] [] t199450 = true := by
  decide +kernel
def t199449 : CertTree := (.dual 2 [(1,p 0x4c739c18c6)] [])
theorem t199449_ok : checkTreeNode 11 72 13 [5,1,0,8,2,9,0,0,4,3] [12] [] t199449 = true := by
  decide +kernel
def t199448 : CertTree := (.conflictDup 0 3 4 6)
theorem t199448_ok : checkTreeNode 11 72 13 [5,1,8,0,2,12,10,11,4,3] [] [] t199448 = true := by
  decide +kernel
def t199447 : CertTree := (.conflictDup 0 5 6 10)
theorem t199447_ok : checkTreeNode 11 72 13 [5,1,8,12,2,0,10,11,4,3] [] [] t199447 = true := by
  decide +kernel
def t199446 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199446_ok : checkTreeNode 11 72 13 [5,1,8,0,2,0,10,11,4,3] [12] [] t199446 = true := by
  decide +kernel
def t199445 : CertTree := (.advance 4 6 t215989)
theorem t199445_ok : checkTreeNode 11 72 13 [5,1,8,0,2,11,10,12,4,3] [] [] t199445 = true := by
  dsimp only [t199445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215989_ok]
  decide +kernel
def t199444 : CertTree := (.conflictDup 1 4 5 7)
theorem t199444_ok : checkTreeNode 11 72 13 [5,1,8,12,2,11,10,0,4,3] [] [] t199444 = true := by
  decide +kernel
def t199443 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199443_ok : checkTreeNode 11 72 13 [5,1,8,0,2,11,10,0,4,3] [12] [] t199443 = true := by
  decide +kernel
def t172242 : CertTree := (.advance 7 9 t199487)
theorem t172242_ok : checkTreeNode 11 72 12 [5,1,0,0,2,9,10,8,4,3] [] [] t172242 = true := by
  dsimp only [t172242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199487_ok]
  decide +kernel
def t172241 : CertTree := (.advance 7 9 t199486)
theorem t172241_ok : checkTreeNode 11 72 12 [5,1,0,9,2,0,10,8,4,3] [] [] t172241 = true := by
  dsimp only [t172241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199486_ok]
  decide +kernel
def t172240 : CertTree := (.conflictDup 3 5 7 9)
theorem t172240_ok : checkTreeNode 11 72 12 [5,1,0,11,2,10,8,9,4,3] [] [] t172240 = true := by
  decide +kernel
def t172239 : CertTree := (.conflictDup 0 3 6 8)
theorem t172239_ok : checkTreeNode 11 72 12 [5,1,11,0,2,10,8,9,4,3] [] [] t172239 = true := by
  decide +kernel
def t172238 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t172238_ok : checkTreeNode 11 72 12 [5,1,0,0,2,10,8,9,4,3] [11] [] t172238 = true := by
  decide +kernel
def t172237 : CertTree := (.conflictDup 4 6 7 9)
theorem t172237_ok : checkTreeNode 11 72 12 [5,1,0,10,2,11,8,9,4,3] [] [] t172237 = true := by
  decide +kernel
def t172236 : CertTree := (.conflictDup 1 5 6 10)
theorem t172236_ok : checkTreeNode 11 72 12 [5,1,11,10,2,0,8,9,4,3] [] [] t172236 = true := by
  decide +kernel
def t172235 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172235_ok : checkTreeNode 11 72 12 [5,1,0,10,2,0,8,9,4,3] [11] [] t172235 = true := by
  decide +kernel
def t172234 : CertTree := (.advance 3 5 t199485)
theorem t172234_ok : checkTreeNode 11 72 12 [5,1,0,10,2,9,8,0,4,3] [] [] t172234 = true := by
  dsimp only [t172234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199485_ok]
  decide +kernel
def t172233 : CertTree := (.branch false t199482 [(2,t199483),(5,t199484)])
theorem t172233_ok : checkTreeNode 11 72 12 [5,1,0,9,2,0,8,10,4,3] [] [] t172233 = true := by
  dsimp only [t172233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199482_ok,t199483_ok,t199484_ok]
  decide +kernel
def t172232 : CertTree := (.advance 4 6 t199481)
theorem t172232_ok : checkTreeNode 11 72 12 [5,1,0,9,2,10,8,0,4,3] [] [] t172232 = true := by
  dsimp only [t172232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199481_ok]
  decide +kernel
def t172231 : CertTree := (.conflictDup 0 3 7 9)
theorem t172231_ok : checkTreeNode 11 72 12 [5,1,9,0,2,0,8,11,4,3] [] [] t172231 = true := by
  decide +kernel
def t172230 : CertTree := (.branch false t199478 [(3,t199479),(7,t199480)])
theorem t172230_ok : checkTreeNode 11 72 12 [5,1,9,0,2,11,8,0,4,3] [] [] t172230 = true := by
  dsimp only [t172230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199478_ok,t199479_ok,t199480_ok]
  decide +kernel
def t172229 : CertTree := (.branch false t199475 [(5,t199476),(7,t199477)])
theorem t172229_ok : checkTreeNode 11 72 12 [5,1,9,11,2,0,8,0,4,3] [] [] t172229 = true := by
  dsimp only [t172229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199475_ok,t199476_ok,t199477_ok]
  decide +kernel
def t172228 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172228_ok : checkTreeNode 11 72 12 [5,1,9,0,2,0,8,0,4,3] [11] [] t172228 = true := by
  decide +kernel
def t172227 : CertTree := (.branch false t199472 [(2,t199473),(3,t199474)])
theorem t172227_ok : checkTreeNode 11 72 12 [5,1,0,0,2,8,11,9,4,3] [] [] t172227 = true := by
  dsimp only [t172227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199472_ok,t199473_ok,t199474_ok]
  decide +kernel
def t172226 : CertTree := (.conflictDup 3 5 7 9)
theorem t172226_ok : checkTreeNode 11 72 12 [5,1,0,11,2,8,0,9,4,3] [] [] t172226 = true := by
  decide +kernel
def t172225 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t172225_ok : checkTreeNode 11 72 12 [5,1,11,0,2,8,0,9,4,3] [] [] t172225 = true := by
  decide +kernel
def t172224 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172224_ok : checkTreeNode 11 72 12 [5,1,0,0,2,8,0,9,4,3] [11] [] t172224 = true := by
  decide +kernel
def t172223 : CertTree := (.branch false t199469 [(2,t199470),(3,t199471)])
theorem t172223_ok : checkTreeNode 11 72 12 [5,1,0,0,2,8,9,11,4,3] [] [] t172223 = true := by
  dsimp only [t172223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199469_ok,t199470_ok,t199471_ok]
  decide +kernel
def t172222 : CertTree := (.branch false t199466 [(2,t199467),(7,t199468)])
theorem t172222_ok : checkTreeNode 11 72 12 [5,1,0,11,2,8,9,0,4,3] [] [] t172222 = true := by
  dsimp only [t172222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199466_ok,t199467_ok,t199468_ok]
  decide +kernel
def t172221 : CertTree := (.conflictDup 0 3 5 7)
theorem t172221_ok : checkTreeNode 11 72 12 [5,1,11,0,2,8,9,0,4,3] [] [] t172221 = true := by
  decide +kernel
def t172220 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t172220_ok : checkTreeNode 11 72 12 [5,1,0,0,2,8,9,0,4,3] [11] [] t172220 = true := by
  decide +kernel
def t172219 : CertTree := (.branch false t199462 [(2,t199463),(6,t199464),(7,t199465)])
theorem t172219_ok : checkTreeNode 11 72 12 [5,1,0,9,2,8,0,0,4,3] [] [] t172219 = true := by
  dsimp only [t172219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199462_ok,t199463_ok,t199464_ok,t199465_ok]
  decide +kernel
def t172218 : CertTree := (.branch false t199459 [(2,t199460),(5,t199461)])
theorem t172218_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,11,9,4,3] [] [] t172218 = true := by
  dsimp only [t172218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199459_ok,t199460_ok,t199461_ok]
  decide +kernel
def t172217 : CertTree := (.conflictDup 4 6 7 9)
theorem t172217_ok : checkTreeNode 11 72 12 [5,1,0,8,2,11,0,9,4,3] [] [] t172217 = true := by
  decide +kernel
def t172216 : CertTree := (.dual 16 [(1,p 0x153c63143188),(1,p 0x113c63143188),(8,p 0x1e318c)] [])
theorem t172216_ok : checkTreeNode 11 72 12 [5,1,11,8,2,0,0,9,4,3] [] [] t172216 = true := by
  decide +kernel
def t172215 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172215_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,0,9,4,3] [11] [] t172215 = true := by
  decide +kernel
def t172214 : CertTree := (.branch false t199456 [(2,t199457),(5,t199458)])
theorem t172214_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,9,11,4,3] [] [] t172214 = true := by
  dsimp only [t172214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199456_ok,t199457_ok,t199458_ok]
  decide +kernel
def t172213 : CertTree := (.branch false t199453 [(2,t199454),(7,t199455)])
theorem t172213_ok : checkTreeNode 11 72 12 [5,1,0,8,2,11,9,0,4,3] [] [] t172213 = true := by
  dsimp only [t172213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199453_ok,t199454_ok,t199455_ok]
  decide +kernel
def t172212 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t172212_ok : checkTreeNode 11 72 12 [5,1,11,8,2,0,9,0,4,3] [] [] t172212 = true := by
  decide +kernel
def t172211 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t172211_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,9,0,4,3] [11] [] t172211 = true := by
  decide +kernel
def t172210 : CertTree := (.branch false t199449 [(2,t199450),(6,t199451),(7,t199452)])
theorem t172210_ok : checkTreeNode 11 72 12 [5,1,0,8,2,9,0,0,4,3] [] [] t172210 = true := by
  dsimp only [t172210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199449_ok,t199450_ok,t199451_ok,t199452_ok]
  decide +kernel
def t172209 : CertTree := (.branch false t199446 [(3,t199447),(5,t199448)])
theorem t172209_ok : checkTreeNode 11 72 12 [5,1,8,0,2,0,10,11,4,3] [] [] t172209 = true := by
  dsimp only [t172209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199446_ok,t199447_ok,t199448_ok]
  decide +kernel
def t172208 : CertTree := (.branch false t199443 [(3,t199444),(7,t199445)])
theorem t172208_ok : checkTreeNode 11 72 12 [5,1,8,0,2,11,10,0,4,3] [] [] t172208 = true := by
  dsimp only [t172208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199443_ok,t199444_ok,t199445_ok]
  decide +kernel
def t172207 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t172207_ok : checkTreeNode 11 72 12 [5,1,8,11,2,0,10,0,4,3] [] [] t172207 = true := by
  decide +kernel
def t172206 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172206_ok : checkTreeNode 11 72 12 [5,1,8,0,2,0,10,0,4,3] [11] [] t172206 = true := by
  decide +kernel
def t136979 : CertTree := (.conflictDup 4 6 7 9)
theorem t136979_ok : checkTreeNode 11 72 11 [5,1,0,0,2,10,9,8,4,3] [] [] t136979 = true := by
  decide +kernel
def t136978 : CertTree := (.conflictDup 3 5 7 9)
theorem t136978_ok : checkTreeNode 11 72 11 [5,1,0,10,2,0,9,8,4,3] [] [] t136978 = true := by
  decide +kernel
def t136977 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t136977_ok : checkTreeNode 11 72 11 [5,1,10,0,2,0,9,8,4,3] [] [] t136977 = true := by
  decide +kernel
def t136976 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136976_ok : checkTreeNode 11 72 11 [5,1,0,0,2,0,9,8,4,3] [10] [] t136976 = true := by
  decide +kernel
def t136975 : CertTree := (.advance 4 6 t172242)
theorem t136975_ok : checkTreeNode 11 72 11 [5,1,0,0,2,9,10,8,4,3] [] [] t136975 = true := by
  dsimp only [t136975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172242_ok]
  decide +kernel
def t136974 : CertTree := (.conflictDup 3 5 7 9)
theorem t136974_ok : checkTreeNode 11 72 11 [5,1,0,10,2,9,0,8,4,3] [] [] t136974 = true := by
  decide +kernel
def t136973 : CertTree := (.conflictDup 1 3 4 6)
theorem t136973_ok : checkTreeNode 11 72 11 [5,1,10,0,2,9,0,8,4,3] [] [] t136973 = true := by
  decide +kernel
def t136972 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136972_ok : checkTreeNode 11 72 11 [5,1,0,0,2,9,0,8,4,3] [10] [] t136972 = true := by
  decide +kernel
def t136971 : CertTree := (.advance 3 5 t172241)
theorem t136971_ok : checkTreeNode 11 72 11 [5,1,0,9,2,0,10,8,4,3] [] [] t136971 = true := by
  dsimp only [t136971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172241_ok]
  decide +kernel
def t136970 : CertTree := (.conflictDup 4 6 7 9)
theorem t136970_ok : checkTreeNode 11 72 11 [5,1,0,9,2,10,0,8,4,3] [] [] t136970 = true := by
  decide +kernel
def t136969 : CertTree := (.conflictDup 1 3 3 5)
theorem t136969_ok : checkTreeNode 11 72 11 [5,1,10,9,2,0,0,8,4,3] [] [] t136969 = true := by
  decide +kernel
def t136968 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136968_ok : checkTreeNode 11 72 11 [5,1,0,9,2,0,0,8,4,3] [10] [] t136968 = true := by
  decide +kernel
def t136967 : CertTree := (.branch false t172238 [(2,t172239),(3,t172240)])
theorem t136967_ok : checkTreeNode 11 72 11 [5,1,0,0,2,10,8,9,4,3] [] [] t136967 = true := by
  dsimp only [t136967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172238_ok,t172239_ok,t172240_ok]
  decide +kernel
def t136966 : CertTree := (.branch false t172235 [(2,t172236),(5,t172237)])
theorem t136966_ok : checkTreeNode 11 72 11 [5,1,0,10,2,0,8,9,4,3] [] [] t136966 = true := by
  dsimp only [t136966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172235_ok,t172236_ok,t172237_ok]
  decide +kernel
def t136965 : CertTree := (.conflictDup 0 3 7 10)
theorem t136965_ok : checkTreeNode 11 72 11 [5,1,10,0,2,0,8,9,4,3] [] [] t136965 = true := by
  decide +kernel
def t136964 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136964_ok : checkTreeNode 11 72 11 [5,1,0,0,2,0,8,9,4,3] [10] [] t136964 = true := by
  decide +kernel
def t136963 : CertTree := (.conflictDup 5 7 7 10)
theorem t136963_ok : checkTreeNode 11 72 11 [5,1,0,0,2,9,8,10,4,3] [] [] t136963 = true := by
  decide +kernel
def t136962 : CertTree := (.advance 4 6 t172234)
theorem t136962_ok : checkTreeNode 11 72 11 [5,1,0,10,2,9,8,0,4,3] [] [] t136962 = true := by
  dsimp only [t136962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172234_ok]
  decide +kernel
def t136961 : CertTree := (.conflictDup 1 3 4 6)
theorem t136961_ok : checkTreeNode 11 72 11 [5,1,10,0,2,9,8,0,4,3] [] [] t136961 = true := by
  decide +kernel
def t136960 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136960_ok : checkTreeNode 11 72 11 [5,1,0,0,2,9,8,0,4,3] [10] [] t136960 = true := by
  decide +kernel
def t136959 : CertTree := (.advance 3 5 t172233)
theorem t136959_ok : checkTreeNode 11 72 11 [5,1,0,9,2,0,8,10,4,3] [] [] t136959 = true := by
  dsimp only [t136959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172233_ok]
  decide +kernel
def t136958 : CertTree := (.advance 3 5 t172232)
theorem t136958_ok : checkTreeNode 11 72 11 [5,1,0,9,2,10,8,0,4,3] [] [] t136958 = true := by
  dsimp only [t136958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172232_ok]
  decide +kernel
def t136957 : CertTree := (.conflictDup 1 3 3 5)
theorem t136957_ok : checkTreeNode 11 72 11 [5,1,10,9,2,0,8,0,4,3] [] [] t136957 = true := by
  decide +kernel
def t136956 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136956_ok : checkTreeNode 11 72 11 [5,1,0,9,2,0,8,0,4,3] [10] [] t136956 = true := by
  decide +kernel
def t136955 : CertTree := (.branch false t172228 [(3,t172229),(5,t172230),(7,t172231)])
theorem t136955_ok : checkTreeNode 11 72 11 [5,1,9,0,2,0,8,0,4,3] [] [] t136955 = true := by
  dsimp only [t136955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172228_ok,t172229_ok,t172230_ok,t172231_ok]
  decide +kernel
def t136954 : CertTree := (.branch false t172224 [(2,t172225),(3,t172226),(6,t172227)])
theorem t136954_ok : checkTreeNode 11 72 11 [5,1,0,0,2,8,0,9,4,3] [] [] t136954 = true := by
  dsimp only [t136954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172224_ok,t172225_ok,t172226_ok,t172227_ok]
  decide +kernel
def t136953 : CertTree := (.branch false t172220 [(2,t172221),(3,t172222),(7,t172223)])
theorem t136953_ok : checkTreeNode 11 72 11 [5,1,0,0,2,8,9,0,4,3] [] [] t136953 = true := by
  dsimp only [t136953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172220_ok,t172221_ok,t172222_ok,t172223_ok]
  decide +kernel
def t136952 : CertTree := (.advance 3 5 t172219)
theorem t136952_ok : checkTreeNode 11 72 11 [5,1,0,9,2,8,0,0,4,3] [] [] t136952 = true := by
  dsimp only [t136952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172219_ok]
  decide +kernel
def t136951 : CertTree := (.branch false t172215 [(2,t172216),(5,t172217),(6,t172218)])
theorem t136951_ok : checkTreeNode 11 72 11 [5,1,0,8,2,0,0,9,4,3] [] [] t136951 = true := by
  dsimp only [t136951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172215_ok,t172216_ok,t172217_ok,t172218_ok]
  decide +kernel
def t136950 : CertTree := (.branch false t172211 [(2,t172212),(5,t172213),(7,t172214)])
theorem t136950_ok : checkTreeNode 11 72 11 [5,1,0,8,2,0,9,0,4,3] [] [] t136950 = true := by
  dsimp only [t136950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172211_ok,t172212_ok,t172213_ok,t172214_ok]
  decide +kernel
def t136949 : CertTree := (.advance 4 6 t172210)
theorem t136949_ok : checkTreeNode 11 72 11 [5,1,0,8,2,9,0,0,4,3] [] [] t136949 = true := by
  dsimp only [t136949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172210_ok]
  decide +kernel
def t136948 : CertTree := (.conflictDup 0 3 7 9)
theorem t136948_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,0,10,4,3] [] [] t136948 = true := by
  decide +kernel
def t136947 : CertTree := (.branch false t172206 [(3,t172207),(5,t172208),(7,t172209)])
theorem t136947_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,10,0,4,3] [] [] t136947 = true := by
  dsimp only [t136947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172206_ok,t172207_ok,t172208_ok,t172209_ok]
  decide +kernel
def t136946 : CertTree := (.dual 2 [(1,p 0x4c739c2908)] [])
theorem t136946_ok : checkTreeNode 11 72 11 [5,1,8,0,2,10,0,0,4,3] [] [] t136946 = true := by
  decide +kernel
def t136945 : CertTree := (.dual 10000 [(294,p 0x2aa9e398a),(1471,p 0x2a89e398a),(588,p 0x2a79e318a),(294,p 0x99e318c),(882,p 0x1e318c)] [])
theorem t136945_ok : checkTreeNode 11 72 11 [5,1,8,10,2,0,0,0,4,3] [] [] t136945 = true := by
  decide +kernel
def t136944 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t136944_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,0,0,4,3] [10] [] t136944 = true := by
  decide +kernel
def t98328 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t98328_ok : checkTreeNode 11 72 10 [4,1,0,3,0,2,9,8,7,6] [] [] t98328 = true := by
  decide +kernel
def t98327 : CertTree := (.dual 9999 [(667,p 0xa94730939441c834618830c2),(166,p 0x990730839439c834618830c2)] [])
theorem t98327_ok : checkTreeNode 11 72 10 [4,1,0,3,9,2,0,8,7,6] [] [] t98327 = true := by
  decide +kernel
def t98326 : CertTree := (.conflictDup 1 4 8 10)
theorem t98326_ok : checkTreeNode 11 72 10 [4,1,9,3,0,2,0,8,7,6] [] [] t98326 = true := by
  decide +kernel
def t98325 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98325_ok : checkTreeNode 11 72 10 [4,1,0,3,0,2,0,8,7,6] [9] [] t98325 = true := by
  decide +kernel
def t98324 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t98324_ok : checkTreeNode 11 72 10 [4,1,0,3,0,2,8,9,7,6] [] [] t98324 = true := by
  decide +kernel
def t98323 : CertTree := (.dual 9997 [(714,p 0x15290714830a41442083c718830c2),(715,p 0x4210)] [])
theorem t98323_ok : checkTreeNode 11 72 10 [4,1,0,3,9,2,8,0,7,6] [] [] t98323 = true := by
  decide +kernel
def t98322 : CertTree := (.conflictDup 1 4 8 10)
theorem t98322_ok : checkTreeNode 11 72 10 [4,1,9,3,0,2,8,0,7,6] [] [] t98322 = true := by
  decide +kernel
def t98321 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98321_ok : checkTreeNode 11 72 10 [4,1,0,3,0,2,8,0,7,6] [9] [] t98321 = true := by
  decide +kernel
def t98320 : CertTree := (.dual 10000 [(116,p 0x2a41483c718830c2),(465,p 0x22394824418820c2),(931,p 0x1e314824418820c2)] [])
theorem t98320_ok : checkTreeNode 11 72 10 [4,1,0,3,0,2,9,7,8,6] [] [] t98320 = true := by
  decide +kernel
def t98319 : CertTree := (.conflictDup 3 6 8 10)
theorem t98319_ok : checkTreeNode 11 72 10 [4,1,0,3,9,2,0,7,8,6] [] [] t98319 = true := by
  decide +kernel
def t98318 : CertTree := (.conflictDup 0 3 8 10)
theorem t98318_ok : checkTreeNode 11 72 10 [4,1,9,3,0,2,0,7,8,6] [] [] t98318 = true := by
  decide +kernel
def t98317 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98317_ok : checkTreeNode 11 72 10 [4,1,0,3,0,2,0,7,8,6] [9] [] t98317 = true := by
  decide +kernel
def t98316 : CertTree := (.dual 10000 [(116,p 0x2a41483c718830c2),(465,p 0x22394824418820c2),(931,p 0x1e314824418820c2)] [])
theorem t98316_ok : checkTreeNode 11 72 10 [4,1,0,3,0,2,9,8,6,7] [] [] t98316 = true := by
  decide +kernel
def t98315 : CertTree := (.conflictDup 3 6 7 9)
theorem t98315_ok : checkTreeNode 11 72 10 [4,1,0,3,9,2,0,8,6,7] [] [] t98315 = true := by
  decide +kernel
def t98314 : CertTree := (.conflictDup 1 4 8 10)
theorem t98314_ok : checkTreeNode 11 72 10 [4,1,9,3,0,2,0,8,6,7] [] [] t98314 = true := by
  decide +kernel
def t98313 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98313_ok : checkTreeNode 11 72 10 [4,1,0,3,0,2,0,8,6,7] [9] [] t98313 = true := by
  decide +kernel
def t98036 : CertTree := (.branch false t136976 [(2,t136977),(3,t136978),(5,t136979)])
theorem t98036_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,9,8,4,3] [] [] t98036 = true := by
  dsimp only [t98036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136976_ok,t136977_ok,t136978_ok,t136979_ok]
  decide +kernel
def t98035 : CertTree := (.branch false t136972 [(2,t136973),(3,t136974),(6,t136975)])
theorem t98035_ok : checkTreeNode 11 72 10 [5,1,0,0,2,9,0,8,4,3] [] [] t98035 = true := by
  dsimp only [t98035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136972_ok,t136973_ok,t136974_ok,t136975_ok]
  decide +kernel
def t98034 : CertTree := (.branch false t136968 [(2,t136969),(5,t136970),(6,t136971)])
theorem t98034_ok : checkTreeNode 11 72 10 [5,1,0,9,2,0,0,8,4,3] [] [] t98034 = true := by
  dsimp only [t98034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136968_ok,t136969_ok,t136970_ok,t136971_ok]
  decide +kernel
def t98033 : CertTree := (.conflictDup 0 3 7 10)
theorem t98033_ok : checkTreeNode 11 72 10 [5,1,9,0,2,0,0,8,4,3] [] [] t98033 = true := by
  decide +kernel
def t98032 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t98032_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,0,8,4,3] [9] [] t98032 = true := by
  decide +kernel
def t98031 : CertTree := (.branch false t136964 [(2,t136965),(3,t136966),(5,t136967)])
theorem t98031_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,8,9,4,3] [] [] t98031 = true := by
  dsimp only [t98031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136964_ok,t136965_ok,t136966_ok,t136967_ok]
  decide +kernel
def t98030 : CertTree := (.branch false t136960 [(2,t136961),(3,t136962),(7,t136963)])
theorem t98030_ok : checkTreeNode 11 72 10 [5,1,0,0,2,9,8,0,4,3] [] [] t98030 = true := by
  dsimp only [t98030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136960_ok,t136961_ok,t136962_ok,t136963_ok]
  decide +kernel
def t98029 : CertTree := (.branch false t136956 [(2,t136957),(5,t136958),(7,t136959)])
theorem t98029_ok : checkTreeNode 11 72 10 [5,1,0,9,2,0,8,0,4,3] [] [] t98029 = true := by
  dsimp only [t98029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136956_ok,t136957_ok,t136958_ok,t136959_ok]
  decide +kernel
def t98028 : CertTree := (.advance 1 3 t136955)
theorem t98028_ok : checkTreeNode 11 72 10 [5,1,9,0,2,0,8,0,4,3] [] [] t98028 = true := by
  dsimp only [t98028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136955_ok]
  decide +kernel
def t98027 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98027_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,8,0,4,3] [9] [] t98027 = true := by
  decide +kernel
def t98026 : CertTree := (.advance 4 6 t136954)
theorem t98026_ok : checkTreeNode 11 72 10 [5,1,0,0,2,8,0,9,4,3] [] [] t98026 = true := by
  dsimp only [t98026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136954_ok]
  decide +kernel
def t98025 : CertTree := (.advance 4 6 t136953)
theorem t98025_ok : checkTreeNode 11 72 10 [5,1,0,0,2,8,9,0,4,3] [] [] t98025 = true := by
  dsimp only [t98025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136953_ok]
  decide +kernel
def t98024 : CertTree := (.advance 4 6 t136952)
theorem t98024_ok : checkTreeNode 11 72 10 [5,1,0,9,2,8,0,0,4,3] [] [] t98024 = true := by
  dsimp only [t98024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136952_ok]
  decide +kernel
def t98023 : CertTree := (.conflictDup 1 3 4 6)
theorem t98023_ok : checkTreeNode 11 72 10 [5,1,9,0,2,8,0,0,4,3] [] [] t98023 = true := by
  decide +kernel
def t98022 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98022_ok : checkTreeNode 11 72 10 [5,1,0,0,2,8,0,0,4,3] [9] [] t98022 = true := by
  decide +kernel
def t98021 : CertTree := (.advance 3 5 t136951)
theorem t98021_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,0,9,4,3] [] [] t98021 = true := by
  dsimp only [t98021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136951_ok]
  decide +kernel
def t98020 : CertTree := (.advance 3 5 t136950)
theorem t98020_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,9,0,4,3] [] [] t98020 = true := by
  dsimp only [t98020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136950_ok]
  decide +kernel
def t98019 : CertTree := (.advance 3 5 t136949)
theorem t98019_ok : checkTreeNode 11 72 10 [5,1,0,8,2,9,0,0,4,3] [] [] t98019 = true := by
  dsimp only [t98019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136949_ok]
  decide +kernel
def t98018 : CertTree := (.conflictDup 1 3 3 5)
theorem t98018_ok : checkTreeNode 11 72 10 [5,1,9,8,2,0,0,0,4,3] [] [] t98018 = true := by
  decide +kernel
def t98017 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t98017_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,0,0,4,3] [9] [] t98017 = true := by
  decide +kernel
def t98016 : CertTree := (.branch false t136944 [(3,t136945),(5,t136946),(6,t136947),(7,t136948)])
theorem t98016_ok : checkTreeNode 11 72 10 [5,1,8,0,2,0,0,0,4,3] [] [] t98016 = true := by
  dsimp only [t98016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136944_ok,t136945_ok,t136946_ok,t136947_ok,t136948_ok]
  decide +kernel
def t60371 : CertTree := (.branch false t98325 [(2,t98326),(4,t98327),(6,t98328)])
theorem t60371_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,0,8,7,6] [] [] t60371 = true := by
  dsimp only [t60371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98325_ok,t98326_ok,t98327_ok,t98328_ok]
  decide +kernel
def t60370 : CertTree := (.branch false t98321 [(2,t98322),(4,t98323),(7,t98324)])
theorem t60370_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,8,0,7,6] [] [] t60370 = true := by
  dsimp only [t60370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98321_ok,t98322_ok,t98323_ok,t98324_ok]
  decide +kernel
def t60369 : CertTree := (.conflictDup 3 6 8 10)
theorem t60369_ok : checkTreeNode 11 72 9 [4,1,0,3,8,2,0,0,7,6] [] [] t60369 = true := by
  decide +kernel
def t60368 : CertTree := (.conflictDup 0 3 8 10)
theorem t60368_ok : checkTreeNode 11 72 9 [4,1,8,3,0,2,0,0,7,6] [] [] t60368 = true := by
  decide +kernel
def t60367 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60367_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,0,0,7,6] [8] [] t60367 = true := by
  decide +kernel
def t60366 : CertTree := (.branch false t98317 [(2,t98318),(4,t98319),(6,t98320)])
theorem t60366_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,0,7,8,6] [] [] t60366 = true := by
  dsimp only [t60366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98317_ok,t98318_ok,t98319_ok,t98320_ok]
  decide +kernel
def t60365 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t60365_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,8,7,0,6] [] [] t60365 = true := by
  decide +kernel
def t60364 : CertTree := (.dual 9996 [(694,p 0x54a4a0a94730939441c834618830c2),(139,p 0x54a4a0890730839439c834618830c2),(834,p 0x4a52)] [])
theorem t60364_ok : checkTreeNode 11 72 9 [4,1,0,3,8,2,0,7,0,6] [] [] t60364 = true := by
  decide +kernel
def t60363 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t60363_ok : checkTreeNode 11 72 9 [4,1,8,3,0,2,0,7,0,6] [] [] t60363 = true := by
  decide +kernel
def t60362 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60362_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,0,7,0,6] [8] [] t60362 = true := by
  decide +kernel
def t60361 : CertTree := (.branch false t98313 [(2,t98314),(4,t98315),(6,t98316)])
theorem t60361_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,0,8,6,7] [] [] t60361 = true := by
  dsimp only [t60361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98313_ok,t98314_ok,t98315_ok,t98316_ok]
  decide +kernel
def t60360 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e394824418820c2)] [])
theorem t60360_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,8,0,6,7] [] [] t60360 = true := by
  decide +kernel
def t60359 : CertTree := (.conflictDup 3 6 8 10)
theorem t60359_ok : checkTreeNode 11 72 9 [4,1,0,3,8,2,0,0,6,7] [] [] t60359 = true := by
  decide +kernel
def t60358 : CertTree := (.conflictDup 0 3 8 10)
theorem t60358_ok : checkTreeNode 11 72 9 [4,1,8,3,0,2,0,0,6,7] [] [] t60358 = true := by
  decide +kernel
def t60357 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60357_ok : checkTreeNode 11 72 9 [4,1,0,3,0,2,0,0,6,7] [8] [] t60357 = true := by
  decide +kernel
def t60151 : CertTree := (.branch false t98032 [(2,t98033),(3,t98034),(5,t98035),(6,t98036)])
theorem t60151_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,0,8,4,3] [] [] t60151 = true := by
  dsimp only [t60151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98032_ok,t98033_ok,t98034_ok,t98035_ok,t98036_ok]
  decide +kernel
def t60150 : CertTree := (.branch false t98027 [(2,t98028),(3,t98029),(5,t98030),(7,t98031)])
theorem t60150_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,8,0,4,3] [] [] t60150 = true := by
  dsimp only [t60150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98027_ok,t98028_ok,t98029_ok,t98030_ok,t98031_ok]
  decide +kernel
def t60149 : CertTree := (.branch false t98022 [(2,t98023),(3,t98024),(6,t98025),(7,t98026)])
theorem t60149_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,0,0,4,3] [] [] t60149 = true := by
  dsimp only [t60149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98022_ok,t98023_ok,t98024_ok,t98025_ok,t98026_ok]
  decide +kernel
def t60148 : CertTree := (.branch false t98017 [(2,t98018),(5,t98019),(6,t98020),(7,t98021)])
theorem t60148_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,0,0,4,3] [] [] t60148 = true := by
  dsimp only [t60148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98017_ok,t98018_ok,t98019_ok,t98020_ok,t98021_ok]
  decide +kernel
def t60147 : CertTree := (.advance 1 3 t98016)
theorem t60147_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,0,0,4,3] [] [] t60147 = true := by
  dsimp only [t60147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98016_ok]
  decide +kernel
def t60146 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t60146_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,0,0,4,3] [8] [] t60146 = true := by
  decide +kernel
def t30760 : CertTree := (.branch false t60367 [(2,t60368),(4,t60369),(6,t60370),(7,t60371)])
theorem t30760_ok : checkTreeNode 11 72 8 [4,1,0,3,0,2,0,0,7,6] [] [] t30760 = true := by
  dsimp only [t30760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60367_ok,t60368_ok,t60369_ok,t60370_ok,t60371_ok]
  decide +kernel
def t30759 : CertTree := (.branch false t60362 [(2,t60363),(4,t60364),(6,t60365),(8,t60366)])
theorem t30759_ok : checkTreeNode 11 72 8 [4,1,0,3,0,2,0,7,0,6] [] [] t30759 = true := by
  dsimp only [t30759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60362_ok,t60363_ok,t60364_ok,t60365_ok,t60366_ok]
  decide +kernel
def t30758 : CertTree := (.dual 10000 [(435,p 0xaaa520e290622394834618828c2),(435,p 0xaaa4a0e25061e394824418820c2),(434,p 0xaaa4a0e21061e314824418820c2)] [])
theorem t30758_ok : checkTreeNode 11 72 8 [4,1,0,3,0,2,7,0,0,6] [] [] t30758 = true := by
  decide +kernel
def t30757 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839439c834618830c2),(1389,p 0xaa239ce),(1111,p 0x9a239ce),(834,p 0x264210),(277,p 0x4a52)] [])
theorem t30757_ok : checkTreeNode 11 72 8 [4,1,0,3,7,2,0,0,0,6] [] [] t30757 = true := by
  decide +kernel
def t30756 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t30756_ok : checkTreeNode 11 72 8 [4,1,7,3,0,2,0,0,0,6] [] [] t30756 = true := by
  decide +kernel
def t30755 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30755_ok : checkTreeNode 11 72 8 [4,1,0,3,0,2,0,0,0,6] [7] [] t30755 = true := by
  decide +kernel
def t30754 : CertTree := (.branch false t60357 [(2,t60358),(4,t60359),(6,t60360),(7,t60361)])
theorem t30754_ok : checkTreeNode 11 72 8 [4,1,0,3,0,2,0,0,6,7] [] [] t30754 = true := by
  dsimp only [t30754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60357_ok,t60358_ok,t60359_ok,t60360_ok,t60361_ok]
  decide +kernel
def t30753 : CertTree := (.dual 10003 [(417,p 0x15294914a41528e626414834618830c2),(416,p 0x15294914a41324e61e314824418820c2),(417,p 0x15294914a41120e61a314824418820c2)] [])
theorem t30753_ok : checkTreeNode 11 72 8 [4,1,0,3,0,2,0,7,6,0] [] [] t30753 = true := by
  decide +kernel
def t30752 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30752_ok : checkTreeNode 11 72 8 [4,1,0,3,0,2,7,0,6,0] [] [] t30752 = true := by
  decide +kernel
def t30751 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30751_ok : checkTreeNode 11 72 8 [4,1,0,3,7,2,0,0,6,0] [] [] t30751 = true := by
  decide +kernel
def t30750 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30750_ok : checkTreeNode 11 72 8 [4,1,7,3,0,2,0,0,6,0] [] [] t30750 = true := by
  decide +kernel
def t30749 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30749_ok : checkTreeNode 11 72 8 [4,1,0,3,0,2,0,0,6,0] [7] [] t30749 = true := by
  decide +kernel
def t30643 : CertTree := (.branch false t60146 [(2,t60147),(3,t60148),(5,t60149),(6,t60150),(7,t60151)])
theorem t30643_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,0,0,4,3] [] [] t30643 = true := by
  dsimp only [t30643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60146_ok,t60147_ok,t60148_ok,t60149_ok,t60150_ok,t60151_ok]
  decide +kernel
def t12770 : CertTree := (.branch false t30755 [(2,t30756),(4,t30757),(6,t30758),(7,t30759),(8,t30760)])
theorem t12770_ok : checkTreeNode 11 72 7 [4,1,0,3,0,2,0,0,0,6] [] [] t12770 = true := by
  dsimp only [t12770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30755_ok,t30756_ok,t30757_ok,t30758_ok,t30759_ok,t30760_ok]
  decide +kernel
def t12769 : CertTree := (.branch false t30749 [(2,t30750),(4,t30751),(6,t30752),(7,t30753),(9,t30754)])
theorem t12769_ok : checkTreeNode 11 72 7 [4,1,0,3,0,2,0,0,6,0] [] [] t12769 = true := by
  dsimp only [t12769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30749_ok,t30750_ok,t30751_ok,t30752_ok,t30753_ok,t30754_ok]
  decide +kernel
def t12768 : CertTree := (.dual 9997 [(588,p 0x2aa94941528e622414834618828c2),(392,p 0x2aa94941324e61a314824418820c2),(196,p 0x2aa9494111ce61a314824418820c2),(2157,p 0x2a4a52)] [])
theorem t12768_ok : checkTreeNode 11 72 7 [4,1,0,3,0,2,0,6,0,0] [] [] t12768 = true := by
  decide +kernel
def t12767 : CertTree := (.dual 10003 [(455,p 0x2aaaa520e25061e39482c518820c2),(454,p 0x2aaaa4a0e25061e39482c518820c2),(455,p 0x2aaaa4a0e25061e394824418820c2),(1363,p 0x2a4a52)] [])
theorem t12767_ok : checkTreeNode 11 72 7 [4,1,0,3,0,2,6,0,0,0] [] [] t12767 = true := by
  decide +kernel
def t12766 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12766_ok : checkTreeNode 11 72 7 [4,1,0,3,6,2,0,0,0,0] [] [] t12766 = true := by
  decide +kernel
def t12765 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12765_ok : checkTreeNode 11 72 7 [4,1,6,3,0,2,0,0,0,0] [] [] t12765 = true := by
  decide +kernel
def t12764 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12764_ok : checkTreeNode 11 72 7 [4,1,0,3,0,2,0,0,0,0] [6] [] t12764 = true := by
  decide +kernel
def t12721 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t12721_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,5,6,4,3] [] [] t12721 = true := by
  decide +kernel
def t12720 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t12720_ok : checkTreeNode 11 72 7 [0,1,0,0,2,6,5,0,4,3] [] [] t12720 = true := by
  decide +kernel
def t12719 : CertTree := (.dual 9 [(1,p 0x54a41c890628731058a310b),(1,p 0x21080c6305),(1,p 0x5)] [])
theorem t12719_ok : checkTreeNode 11 72 7 [0,1,0,6,2,0,5,0,4,3] [] [] t12719 = true := by
  decide +kernel
def t12718 : CertTree := (.conflictDup 1 3 8 10)
theorem t12718_ok : checkTreeNode 11 72 7 [0,1,6,0,2,0,5,0,4,3] [] [] t12718 = true := by
  decide +kernel
def t12717 : CertTree := (.conflictDup 0 2 8 10)
theorem t12717_ok : checkTreeNode 11 72 7 [6,1,0,0,2,0,5,0,4,3] [] [] t12717 = true := by
  decide +kernel
def t12716 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12716_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,5,0,4,3] [6] [] t12716 = true := by
  decide +kernel
def t12715 : CertTree := (.advance 8 10 t30643)
theorem t12715_ok : checkTreeNode 11 72 7 [5,1,0,0,2,0,0,0,4,3] [] [] t12715 = true := by
  dsimp only [t12715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30643_ok]
  decide +kernel
def t4038 : CertTree := (.branch false t12764 [(2,t12765),(4,t12766),(6,t12767),(7,t12768),(8,t12769),(9,t12770)])
theorem t4038_ok : checkTreeNode 11 72 6 [4,1,0,3,0,2,0,0,0,0] [] [] t4038 = true := by
  dsimp only [t4038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12764_ok,t12765_ok,t12766_ok,t12767_ok,t12768_ok,t12769_ok,t12770_ok]
  decide +kernel
def t4029 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t4029_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,0,5,4,3] [] [] t4029 = true := by
  decide +kernel
def t4028 : CertTree := (.branch false t12716 [(0,t12717),(2,t12718),(3,t12719),(5,t12720),(7,t12721)])
theorem t4028_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,5,0,4,3] [] [] t4028 = true := by
  dsimp only [t4028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12716_ok,t12717_ok,t12718_ok,t12719_ok,t12720_ok,t12721_ok]
  decide +kernel
def t4027 : CertTree := (.conflictDup 4 6 8 10)
theorem t4027_ok : checkTreeNode 11 72 6 [0,1,0,0,2,5,0,0,4,3] [] [] t4027 = true := by
  decide +kernel
def t4026 : CertTree := (.conflictDup 3 5 8 10)
theorem t4026_ok : checkTreeNode 11 72 6 [0,1,0,5,2,0,0,0,4,3] [] [] t4026 = true := by
  decide +kernel
def t4025 : CertTree := (.dual 10002 [(1667,p 0xaa678e628b14830a4107),(1666,p 0x89e68c6285),(1667,p 0x3)] [])
theorem t4025_ok : checkTreeNode 11 72 6 [0,1,5,0,2,0,0,0,4,3] [] [] t4025 = true := by
  decide +kernel
def t4024 : CertTree := (.advance 0 2 t12715)
theorem t4024_ok : checkTreeNode 11 72 6 [5,1,0,0,2,0,0,0,4,3] [] [] t4024 = true := by
  dsimp only [t4024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12715_ok]
  decide +kernel
def t4023 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t4023_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,0,0,4,3] [5] [] t4023 = true := by
  decide +kernel
def t936 : CertTree := (.dual 16 [(1,p 0x55529282a51cc44829068c3109),(1,p 0x55529282241cc3462904883109),(4,p 0xa929485)] [])
theorem t936_ok : checkTreeNode 11 72 5 [0,1,0,3,0,2,0,4,0,0] [] [] t936 = true := by
  decide +kernel
def t935 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t935_ok : checkTreeNode 11 72 5 [0,1,0,3,0,2,4,0,0,0] [] [] t935 = true := by
  decide +kernel
def t934 : CertTree := (.dual 9999 [(571,p 0x55555528e614728739068c310d),(858,p 0x2aaaa78e73073943863107),(285,p 0x155484203863105),(286,p 0x2a9908405),(2857,p 0x14a503)] [])
theorem t934_ok : checkTreeNode 11 72 5 [0,1,0,3,4,2,0,0,0,0] [] [] t934 = true := by
  decide +kernel
def t933 : CertTree := (.dual 30 [(1,p 0x55555528e622394818a30a510b),(2,p 0x2aaaaa90730f18a40a5189),(2,p 0x155553c739868a5207),(1,p 0x2a52521ce70a5285),(9,p 0x14a503)] [])
theorem t933_ok : checkTreeNode 11 72 5 [0,1,4,3,0,2,0,0,0,0] [] [] t933 = true := by
  decide +kernel
def t932 : CertTree := (.advance 0 2 t4038)
theorem t932_ok : checkTreeNode 11 72 5 [4,1,0,3,0,2,0,0,0,0] [] [] t932 = true := by
  dsimp only [t932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4038_ok]
  decide +kernel
def t931 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44729068a310b),(2,p 0xaaaaaa41cc3c62905883109),(2,p 0xaaaa9e39cc3452903863107),(1,p 0x2a52521ce70a5285),(9,p 0x14a503)] [])
theorem t931_ok : checkTreeNode 11 72 5 [0,1,0,3,0,2,0,0,0,0] [4] [] t931 = true := by
  decide +kernel
def t929 : CertTree := (.branch false t4023 [(0,t4024),(2,t4025),(3,t4026),(5,t4027),(6,t4028),(7,t4029)])
theorem t929_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,0,4,3] [] [] t929 = true := by
  dsimp only [t929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4023_ok,t4024_ok,t4025_ok,t4026_ok,t4027_ok,t4028_ok,t4029_ok]
  decide +kernel
end Pure11L72
