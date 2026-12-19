import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229015 : CertTree := (.conflictDup 3 6 6 10)
theorem t229015_ok : checkTreeNode 11 72 17 [1,3,10,16,5,7,11,9,6,2] [] [] t229015 = true := by
  decide +kernel
def t229014 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t229014_ok : checkTreeNode 11 72 17 [1,3,10,0,5,7,11,9,6,2] [16] [] t229014 = true := by
  decide +kernel
def t226795 : CertTree := (.branch false t229014 [(3,t229015)])
theorem t226795_ok : checkTreeNode 11 72 16 [1,3,10,0,5,7,11,9,6,2] [] [] t226795 = true := by
  dsimp only [t226795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229014_ok,t229015_ok]
  decide +kernel
def t226794 : CertTree := (.conflictDup 1 4 6 10)
theorem t226794_ok : checkTreeNode 11 72 16 [1,3,10,15,5,7,9,11,6,2] [] [] t226794 = true := by
  decide +kernel
def t226793 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t226793_ok : checkTreeNode 11 72 16 [1,3,10,0,5,7,9,11,6,2] [15] [] t226793 = true := by
  decide +kernel
def t226792 : CertTree := (.conflictDup 1 3 7 10)
theorem t226792_ok : checkTreeNode 11 72 16 [1,3,15,9,5,7,13,10,6,2] [11] [] t226792 = true := by
  decide +kernel
def t226791 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226791_ok : checkTreeNode 11 72 16 [1,3,0,9,5,7,13,10,6,2] [15,11] [] t226791 = true := by
  decide +kernel
def t226790 : CertTree := (.conflictDup 1 3 7 10)
theorem t226790_ok : checkTreeNode 11 72 16 [1,3,15,7,5,9,13,10,6,2] [11] [] t226790 = true := by
  decide +kernel
def t226789 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226789_ok : checkTreeNode 11 72 16 [1,3,0,7,5,9,13,10,6,2] [15,11] [] t226789 = true := by
  decide +kernel
def t222484 : CertTree := (.conflictDup 4 7 7 10)
theorem t222484_ok : checkTreeNode 11 72 15 [1,3,9,11,5,10,7,14,6,2] [] [] t222484 = true := by
  decide +kernel
def t222483 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222483_ok : checkTreeNode 11 72 15 [1,3,9,11,5,10,7,0,6,2] [14] [] t222483 = true := by
  decide +kernel
def t222482 : CertTree := (.advance 7 9 t226795)
theorem t222482_ok : checkTreeNode 11 72 15 [1,3,10,0,5,7,11,9,6,2] [] [] t222482 = true := by
  dsimp only [t222482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226795_ok]
  decide +kernel
def t222481 : CertTree := (.conflictDup 1 3 7 9)
theorem t222481_ok : checkTreeNode 11 72 15 [1,3,14,10,5,7,9,11,6,2] [13] [] t222481 = true := by
  decide +kernel
def t222480 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222480_ok : checkTreeNode 11 72 15 [1,3,0,10,5,7,9,11,6,2] [14,13] [] t222480 = true := by
  decide +kernel
def t222479 : CertTree := (.branch false t226793 [(3,t226794)])
theorem t222479_ok : checkTreeNode 11 72 15 [1,3,10,0,5,7,9,11,6,2] [] [] t222479 = true := by
  dsimp only [t222479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226793_ok,t226794_ok]
  decide +kernel
def t222478 : CertTree := (.branch false t226791 [(2,t226792)])
theorem t222478_ok : checkTreeNode 11 72 15 [1,3,0,9,5,7,13,10,6,2] [11] [] t222478 = true := by
  dsimp only [t222478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226791_ok,t226792_ok]
  decide +kernel
def t222477 : CertTree := (.conflictDup 1 3 7 10)
theorem t222477_ok : checkTreeNode 11 72 15 [1,3,14,7,5,11,10,9,6,2] [13] [] t222477 = true := by
  decide +kernel
def t222476 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222476_ok : checkTreeNode 11 72 15 [1,3,0,7,5,11,10,9,6,2] [14,13] [] t222476 = true := by
  decide +kernel
def t222475 : CertTree := (.conflictDup 1 3 7 10)
theorem t222475_ok : checkTreeNode 11 72 15 [1,3,14,7,5,13,11,9,6,2] [10] [] t222475 = true := by
  decide +kernel
def t222474 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222474_ok : checkTreeNode 11 72 15 [1,3,0,7,5,13,11,9,6,2] [14,10] [] t222474 = true := by
  decide +kernel
def t222473 : CertTree := (.conflictDup 1 3 7 9)
theorem t222473_ok : checkTreeNode 11 72 15 [1,3,14,7,5,13,9,11,6,2] [10] [] t222473 = true := by
  decide +kernel
def t222472 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222472_ok : checkTreeNode 11 72 15 [1,3,0,7,5,13,9,11,6,2] [14,10] [] t222472 = true := by
  decide +kernel
def t222471 : CertTree := (.conflictDup 2 4 7 10)
theorem t222471_ok : checkTreeNode 11 72 15 [1,3,14,7,5,11,9,13,6,2] [10] [] t222471 = true := by
  decide +kernel
def t222470 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222470_ok : checkTreeNode 11 72 15 [1,3,0,7,5,11,9,13,6,2] [14,10] [] t222470 = true := by
  decide +kernel
def t222469 : CertTree := (.branch false t226789 [(2,t226790)])
theorem t222469_ok : checkTreeNode 11 72 15 [1,3,0,7,5,9,13,10,6,2] [11] [] t222469 = true := by
  dsimp only [t222469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226789_ok,t226790_ok]
  decide +kernel
def t212441 : CertTree := (.conflictDup 0 4 6 10)
theorem t212441_ok : checkTreeNode 11 72 14 [1,3,13,10,5,9,7,12,6,2] [11] [] t212441 = true := by
  decide +kernel
def t212440 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212440_ok : checkTreeNode 11 72 14 [1,3,0,10,5,9,7,12,6,2] [13,11] [] t212440 = true := by
  decide +kernel
def t212439 : CertTree := (.conflictDup 2 5 6 10)
theorem t212439_ok : checkTreeNode 11 72 14 [1,3,13,9,5,10,7,12,6,2] [11] [] t212439 = true := by
  decide +kernel
def t212438 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212438_ok : checkTreeNode 11 72 14 [1,3,0,9,5,10,7,12,6,2] [13,11] [] t212438 = true := by
  decide +kernel
def t212437 : CertTree := (.branch false t222483 [(7,t222484)])
theorem t212437_ok : checkTreeNode 11 72 14 [1,3,9,11,5,10,7,0,6,2] [] [] t212437 = true := by
  dsimp only [t212437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222483_ok,t222484_ok]
  decide +kernel
def t212436 : CertTree := (.conflictDup 1 4 6 10)
theorem t212436_ok : checkTreeNode 11 72 14 [1,3,13,11,5,10,7,12,6,2] [9] [] t212436 = true := by
  decide +kernel
def t212435 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212435_ok : checkTreeNode 11 72 14 [1,3,0,11,5,10,7,12,6,2] [13,9] [] t212435 = true := by
  decide +kernel
def t212434 : CertTree := (.advance 0 3 t222482)
theorem t212434_ok : checkTreeNode 11 72 14 [1,3,10,0,5,7,11,9,6,2] [] [] t212434 = true := by
  dsimp only [t212434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222482_ok]
  decide +kernel
def t212433 : CertTree := (.conflictDup 0 3 7 9)
theorem t212433_ok : checkTreeNode 11 72 14 [1,3,13,10,5,7,9,11,6,2] [] [] t212433 = true := by
  decide +kernel
def t212432 : CertTree := (.branch false t222480 [(2,t222481)])
theorem t212432_ok : checkTreeNode 11 72 14 [1,3,0,10,5,7,9,11,6,2] [13] [] t212432 = true := by
  dsimp only [t212432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222480_ok,t222481_ok]
  decide +kernel
def t212431 : CertTree := (.conflictDup 4 7 7 10)
theorem t212431_ok : checkTreeNode 11 72 14 [1,3,0,10,5,7,9,13,6,2] [11] [] t212431 = true := by
  decide +kernel
def t212430 : CertTree := (.conflictDup 1 3 5 7)
theorem t212430_ok : checkTreeNode 11 72 14 [1,3,13,10,5,7,9,0,6,2] [11] [] t212430 = true := by
  decide +kernel
def t212429 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212429_ok : checkTreeNode 11 72 14 [1,3,0,10,5,7,9,0,6,2] [13,11] [] t212429 = true := by
  decide +kernel
def t212428 : CertTree := (.advance 0 3 t222479)
theorem t212428_ok : checkTreeNode 11 72 14 [1,3,10,0,5,7,9,11,6,2] [] [] t212428 = true := by
  dsimp only [t212428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222479_ok]
  decide +kernel
def t212427 : CertTree := (.advance 3 5 t222478)
theorem t212427_ok : checkTreeNode 11 72 14 [1,3,0,9,5,7,13,10,6,2] [11] [] t212427 = true := by
  dsimp only [t212427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222478_ok]
  decide +kernel
def t212426 : CertTree := (.conflictDup 1 3 7 9)
theorem t212426_ok : checkTreeNode 11 72 14 [1,3,13,9,5,7,0,10,6,2] [11] [] t212426 = true := by
  decide +kernel
def t212425 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212425_ok : checkTreeNode 11 72 14 [1,3,0,9,5,7,0,10,6,2] [13,11] [] t212425 = true := by
  decide +kernel
def t212424 : CertTree := (.conflictDup 3 6 7 10)
theorem t212424_ok : checkTreeNode 11 72 14 [1,3,0,9,5,7,10,13,6,2] [11] [] t212424 = true := by
  decide +kernel
def t212423 : CertTree := (.conflictDup 0 3 5 7)
theorem t212423_ok : checkTreeNode 11 72 14 [1,3,13,9,5,7,10,0,6,2] [11] [] t212423 = true := by
  decide +kernel
def t212422 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212422_ok : checkTreeNode 11 72 14 [1,3,0,9,5,7,10,0,6,2] [13,11] [] t212422 = true := by
  decide +kernel
def t212421 : CertTree := (.conflictDup 0 3 7 10)
theorem t212421_ok : checkTreeNode 11 72 14 [1,3,13,7,5,11,10,9,6,2] [] [] t212421 = true := by
  decide +kernel
def t212420 : CertTree := (.branch false t222476 [(2,t222477)])
theorem t212420_ok : checkTreeNode 11 72 14 [1,3,0,7,5,11,10,9,6,2] [13] [] t212420 = true := by
  dsimp only [t212420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222476_ok,t222477_ok]
  decide +kernel
def t212419 : CertTree := (.conflictDup 3 6 6 9)
theorem t212419_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,10,9,6,2] [11] [] t212419 = true := by
  decide +kernel
def t212418 : CertTree := (.conflictDup 0 3 7 10)
theorem t212418_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,10,9,6,2] [11] [] t212418 = true := by
  decide +kernel
def t212417 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212417_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,10,9,6,2] [13,11] [] t212417 = true := by
  decide +kernel
def t212416 : CertTree := (.branch false t222474 [(2,t222475)])
theorem t212416_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,11,9,6,2] [10] [] t212416 = true := by
  dsimp only [t212416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222474_ok,t222475_ok]
  decide +kernel
def t212415 : CertTree := (.conflictDup 0 3 7 10)
theorem t212415_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,11,9,6,2] [10] [] t212415 = true := by
  decide +kernel
def t212414 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212414_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,11,9,6,2] [13,10] [] t212414 = true := by
  decide +kernel
def t212413 : CertTree := (.conflictDup 4 6 7 10)
theorem t212413_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,9,10,6,2] [11] [] t212413 = true := by
  decide +kernel
def t212412 : CertTree := (.conflictDup 1 3 7 9)
theorem t212412_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,9,10,6,2] [11] [] t212412 = true := by
  decide +kernel
def t212411 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212411_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,9,10,6,2] [13,11] [] t212411 = true := by
  decide +kernel
def t212410 : CertTree := (.conflictDup 5 7 7 9)
theorem t212410_ok : checkTreeNode 11 72 14 [1,3,0,7,5,10,9,13,6,2] [11] [] t212410 = true := by
  decide +kernel
def t212409 : CertTree := (.conflictDup 0 4 4 7)
theorem t212409_ok : checkTreeNode 11 72 14 [1,3,13,7,5,10,9,0,6,2] [11] [] t212409 = true := by
  decide +kernel
def t212408 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212408_ok : checkTreeNode 11 72 14 [1,3,0,7,5,10,9,0,6,2] [13,11] [] t212408 = true := by
  decide +kernel
def t212407 : CertTree := (.branch false t222472 [(2,t222473)])
theorem t212407_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,9,11,6,2] [10] [] t212407 = true := by
  dsimp only [t212407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222472_ok,t222473_ok]
  decide +kernel
def t212406 : CertTree := (.conflictDup 0 3 7 9)
theorem t212406_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,9,11,6,2] [10] [] t212406 = true := by
  decide +kernel
def t212405 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212405_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,9,11,6,2] [13,10] [] t212405 = true := by
  decide +kernel
def t212404 : CertTree := (.branch false t222470 [(2,t222471)])
theorem t212404_ok : checkTreeNode 11 72 14 [1,3,0,7,5,11,9,13,6,2] [10] [] t212404 = true := by
  dsimp only [t212404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222470_ok,t222471_ok]
  decide +kernel
def t212403 : CertTree := (.conflictDup 2 4 5 7)
theorem t212403_ok : checkTreeNode 11 72 14 [1,3,13,7,5,11,9,0,6,2] [10] [] t212403 = true := by
  decide +kernel
def t212402 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212402_ok : checkTreeNode 11 72 14 [1,3,0,7,5,11,9,0,6,2] [13,10] [] t212402 = true := by
  decide +kernel
def t212401 : CertTree := (.advance 4 6 t222469)
theorem t212401_ok : checkTreeNode 11 72 14 [1,3,0,7,5,9,13,10,6,2] [11] [] t212401 = true := by
  dsimp only [t212401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222469_ok]
  decide +kernel
def t212400 : CertTree := (.conflictDup 1 3 7 9)
theorem t212400_ok : checkTreeNode 11 72 14 [1,3,13,7,5,9,0,10,6,2] [11] [] t212400 = true := by
  decide +kernel
def t212399 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212399_ok : checkTreeNode 11 72 14 [1,3,0,7,5,9,0,10,6,2] [13,11] [] t212399 = true := by
  decide +kernel
def t212398 : CertTree := (.conflictDup 3 6 7 10)
theorem t212398_ok : checkTreeNode 11 72 14 [1,3,0,7,5,9,10,13,6,2] [11] [] t212398 = true := by
  decide +kernel
def t212397 : CertTree := (.conflictDup 0 4 4 7)
theorem t212397_ok : checkTreeNode 11 72 14 [1,3,13,7,5,9,10,0,6,2] [11] [] t212397 = true := by
  decide +kernel
def t212396 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212396_ok : checkTreeNode 11 72 14 [1,3,0,7,5,9,10,0,6,2] [13,11] [] t212396 = true := by
  decide +kernel
def t192636 : CertTree := (.branch false t212440 [(2,t212441)])
theorem t192636_ok : checkTreeNode 11 72 13 [1,3,0,10,5,9,7,12,6,2] [11] [] t192636 = true := by
  dsimp only [t192636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212440_ok,t212441_ok]
  decide +kernel
def t192635 : CertTree := (.conflictDup 0 3 5 7)
theorem t192635_ok : checkTreeNode 11 72 13 [1,3,12,10,5,9,7,0,6,2] [11] [] t192635 = true := by
  decide +kernel
def t192634 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192634_ok : checkTreeNode 11 72 13 [1,3,0,10,5,9,7,0,6,2] [12,11] [] t192634 = true := by
  decide +kernel
def t192633 : CertTree := (.conflictDup 4 6 6 8)
theorem t192633_ok : checkTreeNode 11 72 13 [1,3,0,9,5,12,7,10,6,2] [11] [] t192633 = true := by
  decide +kernel
def t192632 : CertTree := (.conflictDup 0 3 7 9)
theorem t192632_ok : checkTreeNode 11 72 13 [1,3,12,9,5,0,7,10,6,2] [11] [] t192632 = true := by
  decide +kernel
def t192631 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192631_ok : checkTreeNode 11 72 13 [1,3,0,9,5,0,7,10,6,2] [12,11] [] t192631 = true := by
  decide +kernel
def t192630 : CertTree := (.branch false t212438 [(2,t212439)])
theorem t192630_ok : checkTreeNode 11 72 13 [1,3,0,9,5,10,7,12,6,2] [11] [] t192630 = true := by
  dsimp only [t192630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212438_ok,t212439_ok]
  decide +kernel
def t192629 : CertTree := (.conflictDup 1 3 4 6)
theorem t192629_ok : checkTreeNode 11 72 13 [1,3,12,9,5,10,7,0,6,2] [11] [] t192629 = true := by
  decide +kernel
def t192628 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192628_ok : checkTreeNode 11 72 13 [1,3,0,9,5,10,7,0,6,2] [12,11] [] t192628 = true := by
  decide +kernel
def t192627 : CertTree := (.conflictDup 5 7 7 10)
theorem t192627_ok : checkTreeNode 11 72 13 [1,3,0,9,5,12,7,11,6,2] [10] [] t192627 = true := by
  decide +kernel
def t192626 : CertTree := (.conflictDup 2 5 6 10)
theorem t192626_ok : checkTreeNode 11 72 13 [1,3,12,9,5,0,7,11,6,2] [10] [] t192626 = true := by
  decide +kernel
def t192625 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192625_ok : checkTreeNode 11 72 13 [1,3,0,9,5,0,7,11,6,2] [12,10] [] t192625 = true := by
  decide +kernel
def t192624 : CertTree := (.conflictDup 5 7 7 9)
theorem t192624_ok : checkTreeNode 11 72 13 [1,3,0,9,5,11,7,12,6,2] [10] [] t192624 = true := by
  decide +kernel
def t192623 : CertTree := (.conflictDup 0 3 4 6)
theorem t192623_ok : checkTreeNode 11 72 13 [1,3,12,9,5,11,7,0,6,2] [10] [] t192623 = true := by
  decide +kernel
def t192622 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192622_ok : checkTreeNode 11 72 13 [1,3,0,9,5,11,7,0,6,2] [12,10] [] t192622 = true := by
  decide +kernel
def t192621 : CertTree := (.advance 0 3 t212437)
theorem t192621_ok : checkTreeNode 11 72 13 [1,3,9,11,5,10,7,0,6,2] [] [] t192621 = true := by
  dsimp only [t192621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212437_ok]
  decide +kernel
def t192620 : CertTree := (.branch false t212435 [(2,t212436)])
theorem t192620_ok : checkTreeNode 11 72 13 [1,3,0,11,5,10,7,12,6,2] [9] [] t192620 = true := by
  dsimp only [t192620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212435_ok,t212436_ok]
  decide +kernel
def t192619 : CertTree := (.conflictDup 1 3 4 6)
theorem t192619_ok : checkTreeNode 11 72 13 [1,3,12,11,5,10,7,0,6,2] [9] [] t192619 = true := by
  decide +kernel
def t192618 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192618_ok : checkTreeNode 11 72 13 [1,3,0,11,5,10,7,0,6,2] [12,9] [] t192618 = true := by
  decide +kernel
def t192617 : CertTree := (.conflictDup 5 7 7 10)
theorem t192617_ok : checkTreeNode 11 72 13 [1,3,0,10,5,12,7,11,6,2] [9] [] t192617 = true := by
  decide +kernel
def t192616 : CertTree := (.conflictDup 0 4 6 10)
theorem t192616_ok : checkTreeNode 11 72 13 [1,3,12,10,5,0,7,11,6,2] [9] [] t192616 = true := by
  decide +kernel
def t192615 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192615_ok : checkTreeNode 11 72 13 [1,3,0,10,5,0,7,11,6,2] [12,9] [] t192615 = true := by
  decide +kernel
def t192614 : CertTree := (.conflictDup 5 7 7 9)
theorem t192614_ok : checkTreeNode 11 72 13 [1,3,0,10,5,11,7,12,6,2] [9] [] t192614 = true := by
  decide +kernel
def t192613 : CertTree := (.conflictDup 0 3 4 6)
theorem t192613_ok : checkTreeNode 11 72 13 [1,3,12,10,5,11,7,0,6,2] [9] [] t192613 = true := by
  decide +kernel
def t192612 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192612_ok : checkTreeNode 11 72 13 [1,3,0,10,5,11,7,0,6,2] [12,9] [] t192612 = true := by
  decide +kernel
def t192611 : CertTree := (.advance 1 3 t212434)
theorem t192611_ok : checkTreeNode 11 72 13 [1,3,10,0,5,7,11,9,6,2] [] [] t192611 = true := by
  dsimp only [t192611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212434_ok]
  decide +kernel
def t192610 : CertTree := (.branch false t212432 [(2,t212433)])
theorem t192610_ok : checkTreeNode 11 72 13 [1,3,0,10,5,7,9,11,6,2] [] [] t192610 = true := by
  dsimp only [t192610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212432_ok,t212433_ok]
  decide +kernel
def t192609 : CertTree := (.branch false t212429 [(2,t212430),(7,t212431)])
theorem t192609_ok : checkTreeNode 11 72 13 [1,3,0,10,5,7,9,0,6,2] [11] [] t192609 = true := by
  dsimp only [t192609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212429_ok,t212430_ok,t212431_ok]
  decide +kernel
def t192608 : CertTree := (.advance 1 3 t212428)
theorem t192608_ok : checkTreeNode 11 72 13 [1,3,10,0,5,7,9,11,6,2] [] [] t192608 = true := by
  dsimp only [t192608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212428_ok]
  decide +kernel
def t192607 : CertTree := (.branch false t212425 [(2,t212426),(6,t212427)])
theorem t192607_ok : checkTreeNode 11 72 13 [1,3,0,9,5,7,0,10,6,2] [11] [] t192607 = true := by
  dsimp only [t192607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212425_ok,t212426_ok,t212427_ok]
  decide +kernel
def t192606 : CertTree := (.branch false t212422 [(2,t212423),(7,t212424)])
theorem t192606_ok : checkTreeNode 11 72 13 [1,3,0,9,5,7,10,0,6,2] [11] [] t192606 = true := by
  dsimp only [t192606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212422_ok,t212423_ok,t212424_ok]
  decide +kernel
def t192605 : CertTree := (.branch false t212420 [(2,t212421)])
theorem t192605_ok : checkTreeNode 11 72 13 [1,3,0,7,5,11,10,9,6,2] [] [] t192605 = true := by
  dsimp only [t192605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212420_ok,t212421_ok]
  decide +kernel
def t192604 : CertTree := (.branch false t212417 [(2,t212418),(5,t212419)])
theorem t192604_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,10,9,6,2] [11] [] t192604 = true := by
  dsimp only [t192604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212417_ok,t212418_ok,t212419_ok]
  decide +kernel
def t192603 : CertTree := (.branch false t212414 [(2,t212415),(5,t212416)])
theorem t192603_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,11,9,6,2] [10] [] t192603 = true := by
  dsimp only [t192603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212414_ok,t212415_ok,t212416_ok]
  decide +kernel
def t192602 : CertTree := (.branch false t212411 [(2,t212412),(5,t212413)])
theorem t192602_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,9,10,6,2] [11] [] t192602 = true := by
  dsimp only [t192602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212411_ok,t212412_ok,t212413_ok]
  decide +kernel
def t192601 : CertTree := (.branch false t212408 [(2,t212409),(7,t212410)])
theorem t192601_ok : checkTreeNode 11 72 13 [1,3,0,7,5,10,9,0,6,2] [11] [] t192601 = true := by
  dsimp only [t192601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212408_ok,t212409_ok,t212410_ok]
  decide +kernel
def t192600 : CertTree := (.branch false t212405 [(2,t212406),(5,t212407)])
theorem t192600_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,9,11,6,2] [10] [] t192600 = true := by
  dsimp only [t192600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212405_ok,t212406_ok,t212407_ok]
  decide +kernel
def t192599 : CertTree := (.branch false t212402 [(2,t212403),(7,t212404)])
theorem t192599_ok : checkTreeNode 11 72 13 [1,3,0,7,5,11,9,0,6,2] [10] [] t192599 = true := by
  dsimp only [t192599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212402_ok,t212403_ok,t212404_ok]
  decide +kernel
def t192598 : CertTree := (.branch false t212399 [(2,t212400),(6,t212401)])
theorem t192598_ok : checkTreeNode 11 72 13 [1,3,0,7,5,9,0,10,6,2] [11] [] t192598 = true := by
  dsimp only [t192598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212399_ok,t212400_ok,t212401_ok]
  decide +kernel
def t192597 : CertTree := (.branch false t212396 [(2,t212397),(7,t212398)])
theorem t192597_ok : checkTreeNode 11 72 13 [1,3,0,7,5,9,10,0,6,2] [11] [] t192597 = true := by
  dsimp only [t192597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212396_ok,t212397_ok,t212398_ok]
  decide +kernel
def t163462 : CertTree := (.conflictDup 3 6 6 10)
theorem t163462_ok : checkTreeNode 11 72 12 [1,3,0,11,5,9,10,7,6,2] [] [] t163462 = true := by
  decide +kernel
def t163461 : CertTree := (.conflictDup 0 3 7 10)
theorem t163461_ok : checkTreeNode 11 72 12 [1,3,11,0,5,9,10,7,6,2] [] [] t163461 = true := by
  decide +kernel
def t163460 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x1618c6),(1,p 0x1218c6)] [])
theorem t163460_ok : checkTreeNode 11 72 12 [1,3,0,0,5,9,10,7,6,2] [11] [] t163460 = true := by
  decide +kernel
def t163459 : CertTree := (.conflictDup 3 6 6 10)
theorem t163459_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,10,7,6,2] [] [] t163459 = true := by
  decide +kernel
def t163458 : CertTree := (.conflictDup 0 3 7 10)
theorem t163458_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,10,7,6,2] [] [] t163458 = true := by
  decide +kernel
def t163457 : CertTree := (.dual 2 [(1,p 0xd18c50e18c4)] [])
theorem t163457_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,10,7,6,2] [11] [] t163457 = true := by
  decide +kernel
def t163456 : CertTree := (.conflictDup 4 6 6 8)
theorem t163456_ok : checkTreeNode 11 72 12 [1,3,10,0,5,11,7,9,6,2] [] [] t163456 = true := by
  decide +kernel
def t163455 : CertTree := (.conflictDup 1 4 6 10)
theorem t163455_ok : checkTreeNode 11 72 12 [1,3,10,11,5,0,7,9,6,2] [] [] t163455 = true := by
  decide +kernel
def t163454 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(1,p 0x3463142908)] [])
theorem t163454_ok : checkTreeNode 11 72 12 [1,3,10,0,5,0,7,9,6,2] [11] [] t163454 = true := by
  decide +kernel
def t163453 : CertTree := (.conflictDup 3 6 6 9)
theorem t163453_ok : checkTreeNode 11 72 12 [1,3,0,10,5,9,7,11,6,2] [] [] t163453 = true := by
  decide +kernel
def t163452 : CertTree := (.conflictDup 2 4 4 7)
theorem t163452_ok : checkTreeNode 11 72 12 [1,3,11,10,5,9,7,0,6,2] [] [] t163452 = true := by
  decide +kernel
def t163451 : CertTree := (.branch false t192634 [(2,t192635),(7,t192636)])
theorem t163451_ok : checkTreeNode 11 72 12 [1,3,0,10,5,9,7,0,6,2] [11] [] t163451 = true := by
  dsimp only [t163451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192634_ok,t192635_ok,t192636_ok]
  decide +kernel
def t163450 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t163450_ok : checkTreeNode 11 72 12 [1,3,0,0,5,9,7,11,6,2] [10] [] t163450 = true := by
  decide +kernel
def t163449 : CertTree := (.conflictDup 3 5 5 7)
theorem t163449_ok : checkTreeNode 11 72 12 [1,3,0,11,5,9,7,0,6,2] [10] [] t163449 = true := by
  decide +kernel
def t163448 : CertTree := (.conflictDup 1 3 4 6)
theorem t163448_ok : checkTreeNode 11 72 12 [1,3,11,0,5,9,7,0,6,2] [10] [] t163448 = true := by
  decide +kernel
def t163447 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163447_ok : checkTreeNode 11 72 12 [1,3,0,0,5,9,7,0,6,2] [11,10] [] t163447 = true := by
  decide +kernel
def t163446 : CertTree := (.conflictDup 5 7 7 10)
theorem t163446_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,7,10,6,2] [] [] t163446 = true := by
  decide +kernel
def t163445 : CertTree := (.conflictDup 2 5 6 10)
theorem t163445_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,7,10,6,2] [] [] t163445 = true := by
  decide +kernel
def t163444 : CertTree := (.branch false t192631 [(2,t192632),(5,t192633)])
theorem t163444_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,7,10,6,2] [11] [] t163444 = true := by
  dsimp only [t163444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192631_ok,t192632_ok,t192633_ok]
  decide +kernel
def t163443 : CertTree := (.conflictDup 5 7 7 9)
theorem t163443_ok : checkTreeNode 11 72 12 [1,3,0,9,5,10,7,11,6,2] [] [] t163443 = true := by
  decide +kernel
def t163442 : CertTree := (.conflictDup 0 3 4 6)
theorem t163442_ok : checkTreeNode 11 72 12 [1,3,11,9,5,10,7,0,6,2] [] [] t163442 = true := by
  decide +kernel
def t163441 : CertTree := (.branch false t192628 [(2,t192629),(7,t192630)])
theorem t163441_ok : checkTreeNode 11 72 12 [1,3,0,9,5,10,7,0,6,2] [11] [] t163441 = true := by
  dsimp only [t163441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192628_ok,t192629_ok,t192630_ok]
  decide +kernel
def t163440 : CertTree := (.branch false t192625 [(2,t192626),(5,t192627)])
theorem t163440_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,7,11,6,2] [10] [] t163440 = true := by
  dsimp only [t163440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192625_ok,t192626_ok,t192627_ok]
  decide +kernel
def t163439 : CertTree := (.branch false t192622 [(2,t192623),(7,t192624)])
theorem t163439_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,7,0,6,2] [10] [] t163439 = true := by
  dsimp only [t163439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192622_ok,t192623_ok,t192624_ok]
  decide +kernel
def t163438 : CertTree := (.conflictDup 1 3 3 5)
theorem t163438_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,7,0,6,2] [10] [] t163438 = true := by
  decide +kernel
def t163437 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163437_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,7,0,6,2] [11,10] [] t163437 = true := by
  decide +kernel
def t163436 : CertTree := (.conflictDup 5 7 7 10)
theorem t163436_ok : checkTreeNode 11 72 12 [1,3,9,0,5,11,7,10,6,2] [] [] t163436 = true := by
  decide +kernel
def t163435 : CertTree := (.conflictDup 3 5 7 9)
theorem t163435_ok : checkTreeNode 11 72 12 [1,3,9,11,5,0,7,10,6,2] [] [] t163435 = true := by
  decide +kernel
def t163434 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(1,p 0x3463142908)] [])
theorem t163434_ok : checkTreeNode 11 72 12 [1,3,9,0,5,0,7,10,6,2] [11] [] t163434 = true := by
  decide +kernel
def t163433 : CertTree := (.conflictDup 5 7 7 9)
theorem t163433_ok : checkTreeNode 11 72 12 [1,3,9,0,5,10,7,11,6,2] [] [] t163433 = true := by
  decide +kernel
def t163432 : CertTree := (.advance 1 3 t192621)
theorem t163432_ok : checkTreeNode 11 72 12 [1,3,9,11,5,10,7,0,6,2] [] [] t163432 = true := by
  dsimp only [t163432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192621_ok]
  decide +kernel
def t163431 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t163431_ok : checkTreeNode 11 72 12 [1,3,9,0,5,10,7,0,6,2] [11] [] t163431 = true := by
  decide +kernel
def t163430 : CertTree := (.conflictDup 2 4 7 10)
theorem t163430_ok : checkTreeNode 11 72 12 [1,3,9,10,5,0,7,11,6,2] [] [] t163430 = true := by
  decide +kernel
def t163429 : CertTree := (.conflictDup 0 4 4 7)
theorem t163429_ok : checkTreeNode 11 72 12 [1,3,9,10,5,11,7,0,6,2] [] [] t163429 = true := by
  decide +kernel
def t163428 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163428_ok : checkTreeNode 11 72 12 [1,3,9,10,5,0,7,0,6,2] [11] [] t163428 = true := by
  decide +kernel
def t163427 : CertTree := (.conflictDup 5 7 7 9)
theorem t163427_ok : checkTreeNode 11 72 12 [1,3,0,0,5,10,7,11,6,2] [9] [] t163427 = true := by
  decide +kernel
def t163426 : CertTree := (.branch false t192618 [(2,t192619),(7,t192620)])
theorem t163426_ok : checkTreeNode 11 72 12 [1,3,0,11,5,10,7,0,6,2] [9] [] t163426 = true := by
  dsimp only [t163426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192618_ok,t192619_ok,t192620_ok]
  decide +kernel
def t163425 : CertTree := (.conflictDup 0 3 4 6)
theorem t163425_ok : checkTreeNode 11 72 12 [1,3,11,0,5,10,7,0,6,2] [9] [] t163425 = true := by
  decide +kernel
def t163424 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163424_ok : checkTreeNode 11 72 12 [1,3,0,0,5,10,7,0,6,2] [11,9] [] t163424 = true := by
  decide +kernel
def t163423 : CertTree := (.branch false t192615 [(2,t192616),(5,t192617)])
theorem t163423_ok : checkTreeNode 11 72 12 [1,3,0,10,5,0,7,11,6,2] [9] [] t163423 = true := by
  dsimp only [t163423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192615_ok,t192616_ok,t192617_ok]
  decide +kernel
def t163422 : CertTree := (.branch false t192612 [(2,t192613),(7,t192614)])
theorem t163422_ok : checkTreeNode 11 72 12 [1,3,0,10,5,11,7,0,6,2] [9] [] t163422 = true := by
  dsimp only [t163422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192612_ok,t192613_ok,t192614_ok]
  decide +kernel
def t163421 : CertTree := (.conflictDup 0 3 3 5)
theorem t163421_ok : checkTreeNode 11 72 12 [1,3,11,10,5,0,7,0,6,2] [9] [] t163421 = true := by
  decide +kernel
def t163420 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163420_ok : checkTreeNode 11 72 12 [1,3,0,10,5,0,7,0,6,2] [11,9] [] t163420 = true := by
  decide +kernel
def t163419 : CertTree := (.advance 4 6 t192611)
theorem t163419_ok : checkTreeNode 11 72 12 [1,3,10,0,5,7,11,9,6,2] [] [] t163419 = true := by
  dsimp only [t163419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192611_ok]
  decide +kernel
def t163418 : CertTree := (.dual 10000 [(10000,p 0x39ce)] [])
theorem t163418_ok : checkTreeNode 11 72 12 [1,3,10,11,5,7,0,9,6,2] [] [] t163418 = true := by
  decide +kernel
def t163417 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t163417_ok : checkTreeNode 11 72 12 [1,3,10,0,5,7,0,9,6,2] [11] [] t163417 = true := by
  decide +kernel
def t163416 : CertTree := (.advance 4 6 t192610)
theorem t163416_ok : checkTreeNode 11 72 12 [1,3,0,10,5,7,9,11,6,2] [] [] t163416 = true := by
  dsimp only [t163416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192610_ok]
  decide +kernel
def t163415 : CertTree := (.conflictDup 2 4 4 7)
theorem t163415_ok : checkTreeNode 11 72 12 [1,3,11,10,5,7,9,0,6,2] [] [] t163415 = true := by
  decide +kernel
def t163414 : CertTree := (.advance 4 6 t192609)
theorem t163414_ok : checkTreeNode 11 72 12 [1,3,0,10,5,7,9,0,6,2] [11] [] t163414 = true := by
  dsimp only [t163414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192609_ok]
  decide +kernel
def t163413 : CertTree := (.advance 4 6 t192608)
theorem t163413_ok : checkTreeNode 11 72 12 [1,3,10,0,5,7,9,11,6,2] [] [] t163413 = true := by
  dsimp only [t163413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192608_ok]
  decide +kernel
def t163412 : CertTree := (.conflictDup 3 5 5 7)
theorem t163412_ok : checkTreeNode 11 72 12 [1,3,10,11,5,7,9,0,6,2] [] [] t163412 = true := by
  decide +kernel
def t163411 : CertTree := (.dual 5 [(1,p 0xa4202908),(1,p 0x94202908),(1,p 0x2108)] [])
theorem t163411_ok : checkTreeNode 11 72 12 [1,3,10,0,5,7,9,0,6,2] [11] [] t163411 = true := by
  decide +kernel
def t163410 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t163410_ok : checkTreeNode 11 72 12 [1,3,0,0,5,7,9,11,6,2] [10] [] t163410 = true := by
  decide +kernel
def t163409 : CertTree := (.conflictDup 3 5 5 7)
theorem t163409_ok : checkTreeNode 11 72 12 [1,3,0,11,5,7,9,0,6,2] [10] [] t163409 = true := by
  decide +kernel
def t163408 : CertTree := (.dual 5 [(1,p 0xa4202908),(1,p 0x94202908),(1,p 0x2108)] [])
theorem t163408_ok : checkTreeNode 11 72 12 [1,3,11,0,5,7,9,0,6,2] [10] [] t163408 = true := by
  decide +kernel
def t163407 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163407_ok : checkTreeNode 11 72 12 [1,3,0,0,5,7,9,0,6,2] [11,10] [] t163407 = true := by
  decide +kernel
def t163406 : CertTree := (.conflictDup 5 7 7 10)
theorem t163406_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,11,10,6,2] [] [] t163406 = true := by
  decide +kernel
def t163405 : CertTree := (.conflictDup 1 3 3 5)
theorem t163405_ok : checkTreeNode 11 72 12 [1,3,11,9,5,7,0,10,6,2] [] [] t163405 = true := by
  decide +kernel
def t163404 : CertTree := (.advance 4 6 t192607)
theorem t163404_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,0,10,6,2] [11] [] t163404 = true := by
  dsimp only [t163404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192607_ok]
  decide +kernel
def t163403 : CertTree := (.conflictDup 5 7 7 9)
theorem t163403_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,10,11,6,2] [] [] t163403 = true := by
  decide +kernel
def t163402 : CertTree := (.conflictDup 1 3 3 5)
theorem t163402_ok : checkTreeNode 11 72 12 [1,3,11,9,5,7,10,0,6,2] [] [] t163402 = true := by
  decide +kernel
def t163401 : CertTree := (.advance 4 6 t192606)
theorem t163401_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,10,0,6,2] [11] [] t163401 = true := by
  dsimp only [t163401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192606_ok]
  decide +kernel
def t163400 : CertTree := (.advance 3 5 t192605)
theorem t163400_ok : checkTreeNode 11 72 12 [1,3,0,7,5,11,10,9,6,2] [] [] t163400 = true := by
  dsimp only [t163400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192605_ok]
  decide +kernel
def t163399 : CertTree := (.conflictDup 0 3 7 9)
theorem t163399_ok : checkTreeNode 11 72 12 [1,3,11,7,5,0,10,9,6,2] [] [] t163399 = true := by
  decide +kernel
def t163398 : CertTree := (.advance 3 5 t192604)
theorem t163398_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,10,9,6,2] [11] [] t163398 = true := by
  dsimp only [t163398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192604_ok]
  decide +kernel
def t163397 : CertTree := (.advance 3 5 t192603)
theorem t163397_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,11,9,6,2] [10] [] t163397 = true := by
  dsimp only [t163397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192603_ok]
  decide +kernel
def t163396 : CertTree := (.dual 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] [])
theorem t163396_ok : checkTreeNode 11 72 12 [1,3,0,7,5,11,0,9,6,2] [10] [] t163396 = true := by
  decide +kernel
def t163395 : CertTree := (.conflictDup 0 3 7 9)
theorem t163395_ok : checkTreeNode 11 72 12 [1,3,11,7,5,0,0,9,6,2] [10] [] t163395 = true := by
  decide +kernel
def t163394 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t163394_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,0,9,6,2] [11,10] [] t163394 = true := by
  decide +kernel
def t163393 : CertTree := (.conflictDup 4 6 7 9)
theorem t163393_ok : checkTreeNode 11 72 12 [1,3,0,7,5,11,9,10,6,2] [] [] t163393 = true := by
  decide +kernel
def t163392 : CertTree := (.conflictDup 2 4 7 10)
theorem t163392_ok : checkTreeNode 11 72 12 [1,3,11,7,5,0,9,10,6,2] [] [] t163392 = true := by
  decide +kernel
def t163391 : CertTree := (.advance 3 5 t192602)
theorem t163391_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,9,10,6,2] [11] [] t163391 = true := by
  dsimp only [t163391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192602_ok]
  decide +kernel
def t163390 : CertTree := (.conflictDup 5 7 7 10)
theorem t163390_ok : checkTreeNode 11 72 12 [1,3,0,7,5,10,9,11,6,2] [] [] t163390 = true := by
  decide +kernel
def t163389 : CertTree := (.conflictDup 0 3 4 6)
theorem t163389_ok : checkTreeNode 11 72 12 [1,3,11,7,5,10,9,0,6,2] [] [] t163389 = true := by
  decide +kernel
def t163388 : CertTree := (.advance 3 5 t192601)
theorem t163388_ok : checkTreeNode 11 72 12 [1,3,0,7,5,10,9,0,6,2] [11] [] t163388 = true := by
  dsimp only [t163388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192601_ok]
  decide +kernel
def t163387 : CertTree := (.conflictDup 2 4 7 9)
theorem t163387_ok : checkTreeNode 11 72 12 [1,3,10,7,5,0,9,11,6,2] [] [] t163387 = true := by
  decide +kernel
def t163386 : CertTree := (.conflictDup 1 4 5 7)
theorem t163386_ok : checkTreeNode 11 72 12 [1,3,10,7,5,11,9,0,6,2] [] [] t163386 = true := by
  decide +kernel
def t163385 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163385_ok : checkTreeNode 11 72 12 [1,3,10,7,5,0,9,0,6,2] [11] [] t163385 = true := by
  decide +kernel
def t163384 : CertTree := (.advance 3 5 t192600)
theorem t163384_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,9,11,6,2] [10] [] t163384 = true := by
  dsimp only [t163384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192600_ok]
  decide +kernel
def t163383 : CertTree := (.advance 3 5 t192599)
theorem t163383_ok : checkTreeNode 11 72 12 [1,3,0,7,5,11,9,0,6,2] [10] [] t163383 = true := by
  dsimp only [t163383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192599_ok]
  decide +kernel
def t163382 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163382_ok : checkTreeNode 11 72 12 [1,3,11,7,5,0,9,0,6,2] [10] [] t163382 = true := by
  decide +kernel
def t163381 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163381_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,9,0,6,2] [11,10] [] t163381 = true := by
  decide +kernel
def t163380 : CertTree := (.conflictDup 3 6 6 8)
theorem t163380_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,11,10,6,2] [] [] t163380 = true := by
  decide +kernel
def t163379 : CertTree := (.conflictDup 2 4 7 10)
theorem t163379_ok : checkTreeNode 11 72 12 [1,3,11,7,5,9,0,10,6,2] [] [] t163379 = true := by
  decide +kernel
def t163378 : CertTree := (.advance 3 5 t192598)
theorem t163378_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,0,10,6,2] [11] [] t163378 = true := by
  dsimp only [t163378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192598_ok]
  decide +kernel
def t163377 : CertTree := (.conflictDup 5 7 7 10)
theorem t163377_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,10,11,6,2] [] [] t163377 = true := by
  decide +kernel
def t163376 : CertTree := (.conflictDup 1 3 4 6)
theorem t163376_ok : checkTreeNode 11 72 12 [1,3,11,7,5,9,10,0,6,2] [] [] t163376 = true := by
  decide +kernel
def t163375 : CertTree := (.advance 3 5 t192597)
theorem t163375_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,10,0,6,2] [11] [] t163375 = true := by
  dsimp only [t163375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192597_ok]
  decide +kernel
def t126930 : CertTree := (.conflictDup 4 6 7 10)
theorem t126930_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,9,7,6,2] [] [] t126930 = true := by
  decide +kernel
def t126929 : CertTree := (.conflictDup 3 5 7 10)
theorem t126929_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,9,7,6,2] [] [] t126929 = true := by
  decide +kernel
def t126928 : CertTree := (.conflictDup 1 3 7 9)
theorem t126928_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,9,7,6,2] [] [] t126928 = true := by
  decide +kernel
def t126927 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t126927_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,9,7,6,2] [10] [] t126927 = true := by
  decide +kernel
def t126926 : CertTree := (.branch false t163460 [(2,t163461),(3,t163462)])
theorem t126926_ok : checkTreeNode 11 72 11 [1,3,0,0,5,9,10,7,6,2] [] [] t126926 = true := by
  dsimp only [t126926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163460_ok,t163461_ok,t163462_ok]
  decide +kernel
def t126925 : CertTree := (.conflictDup 3 5 7 10)
theorem t126925_ok : checkTreeNode 11 72 11 [1,3,0,10,5,9,0,7,6,2] [] [] t126925 = true := by
  decide +kernel
def t126924 : CertTree := (.conflictDup 1 3 7 9)
theorem t126924_ok : checkTreeNode 11 72 11 [1,3,10,0,5,9,0,7,6,2] [] [] t126924 = true := by
  decide +kernel
def t126923 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t126923_ok : checkTreeNode 11 72 11 [1,3,0,0,5,9,0,7,6,2] [10] [] t126923 = true := by
  decide +kernel
def t126922 : CertTree := (.branch false t163457 [(2,t163458),(5,t163459)])
theorem t126922_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,10,7,6,2] [] [] t126922 = true := by
  dsimp only [t126922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163457_ok,t163458_ok,t163459_ok]
  decide +kernel
def t126921 : CertTree := (.conflictDup 4 6 7 10)
theorem t126921_ok : checkTreeNode 11 72 11 [1,3,0,9,5,10,0,7,6,2] [] [] t126921 = true := by
  decide +kernel
def t126920 : CertTree := (.conflictDup 1 3 7 9)
theorem t126920_ok : checkTreeNode 11 72 11 [1,3,10,9,5,0,0,7,6,2] [] [] t126920 = true := by
  decide +kernel
def t126919 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t126919_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,0,7,6,2] [10] [] t126919 = true := by
  decide +kernel
def t126918 : CertTree := (.conflictDup 5 7 7 10)
theorem t126918_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,7,9,6,2] [] [] t126918 = true := by
  decide +kernel
def t126917 : CertTree := (.conflictDup 3 5 7 9)
theorem t126917_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,7,9,6,2] [] [] t126917 = true := by
  decide +kernel
def t126916 : CertTree := (.branch false t163454 [(3,t163455),(5,t163456)])
theorem t126916_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,7,9,6,2] [] [] t126916 = true := by
  dsimp only [t126916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163454_ok,t163455_ok,t163456_ok]
  decide +kernel
def t126915 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t126915_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,7,9,6,2] [10] [] t126915 = true := by
  decide +kernel
def t126914 : CertTree := (.conflictDup 5 7 7 9)
theorem t126914_ok : checkTreeNode 11 72 11 [1,3,0,0,5,9,7,10,6,2] [] [] t126914 = true := by
  decide +kernel
def t126913 : CertTree := (.branch false t163451 [(2,t163452),(7,t163453)])
theorem t126913_ok : checkTreeNode 11 72 11 [1,3,0,10,5,9,7,0,6,2] [] [] t126913 = true := by
  dsimp only [t126913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163451_ok,t163452_ok,t163453_ok]
  decide +kernel
def t126912 : CertTree := (.conflictDup 0 3 4 6)
theorem t126912_ok : checkTreeNode 11 72 11 [1,3,10,0,5,9,7,0,6,2] [] [] t126912 = true := by
  decide +kernel
def t126911 : CertTree := (.branch false t163447 [(2,t163448),(3,t163449),(7,t163450)])
theorem t126911_ok : checkTreeNode 11 72 11 [1,3,0,0,5,9,7,0,6,2] [10] [] t126911 = true := by
  dsimp only [t126911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163447_ok,t163448_ok,t163449_ok,t163450_ok]
  decide +kernel
def t126910 : CertTree := (.branch false t163444 [(2,t163445),(5,t163446)])
theorem t126910_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,7,10,6,2] [] [] t126910 = true := by
  dsimp only [t126910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163444_ok,t163445_ok,t163446_ok]
  decide +kernel
def t126909 : CertTree := (.branch false t163441 [(2,t163442),(7,t163443)])
theorem t126909_ok : checkTreeNode 11 72 11 [1,3,0,9,5,10,7,0,6,2] [] [] t126909 = true := by
  dsimp only [t126909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163441_ok,t163442_ok,t163443_ok]
  decide +kernel
def t126908 : CertTree := (.conflictDup 0 3 3 5)
theorem t126908_ok : checkTreeNode 11 72 11 [1,3,10,9,5,0,7,0,6,2] [] [] t126908 = true := by
  decide +kernel
def t126907 : CertTree := (.branch false t163437 [(2,t163438),(5,t163439),(7,t163440)])
theorem t126907_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,7,0,6,2] [10] [] t126907 = true := by
  dsimp only [t126907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163437_ok,t163438_ok,t163439_ok,t163440_ok]
  decide +kernel
def t126906 : CertTree := (.branch false t163434 [(3,t163435),(5,t163436)])
theorem t126906_ok : checkTreeNode 11 72 11 [1,3,9,0,5,0,7,10,6,2] [] [] t126906 = true := by
  dsimp only [t126906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163434_ok,t163435_ok,t163436_ok]
  decide +kernel
def t126905 : CertTree := (.branch false t163431 [(3,t163432),(7,t163433)])
theorem t126905_ok : checkTreeNode 11 72 11 [1,3,9,0,5,10,7,0,6,2] [] [] t126905 = true := by
  dsimp only [t126905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163431_ok,t163432_ok,t163433_ok]
  decide +kernel
def t126904 : CertTree := (.branch false t163428 [(5,t163429),(7,t163430)])
theorem t126904_ok : checkTreeNode 11 72 11 [1,3,9,10,5,0,7,0,6,2] [] [] t126904 = true := by
  dsimp only [t126904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163428_ok,t163429_ok,t163430_ok]
  decide +kernel
def t126903 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t126903_ok : checkTreeNode 11 72 11 [1,3,9,0,5,0,7,0,6,2] [10] [] t126903 = true := by
  decide +kernel
def t126902 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t126902_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,7,10,6,2] [9] [] t126902 = true := by
  decide +kernel
def t126901 : CertTree := (.branch false t163424 [(2,t163425),(3,t163426),(7,t163427)])
theorem t126901_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,7,0,6,2] [9] [] t126901 = true := by
  dsimp only [t126901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163424_ok,t163425_ok,t163426_ok,t163427_ok]
  decide +kernel
def t126900 : CertTree := (.branch false t163420 [(2,t163421),(5,t163422),(7,t163423)])
theorem t126900_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,7,0,6,2] [9] [] t126900 = true := by
  dsimp only [t126900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163420_ok,t163421_ok,t163422_ok,t163423_ok]
  decide +kernel
def t126899 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t126899_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,7,0,6,2] [9] [] t126899 = true := by
  decide +kernel
def t126898 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t126898_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,7,0,6,2] [10,9] [] t126898 = true := by
  decide +kernel
def t126897 : CertTree := (.conflictDup 5 7 7 10)
theorem t126897_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,10,9,6,2] [] [] t126897 = true := by
  decide +kernel
def t126896 : CertTree := (.conflictDup 3 5 7 9)
theorem t126896_ok : checkTreeNode 11 72 11 [1,3,0,10,5,7,0,9,6,2] [] [] t126896 = true := by
  decide +kernel
def t126895 : CertTree := (.branch false t163417 [(3,t163418),(6,t163419)])
theorem t126895_ok : checkTreeNode 11 72 11 [1,3,10,0,5,7,0,9,6,2] [] [] t126895 = true := by
  dsimp only [t126895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163417_ok,t163418_ok,t163419_ok]
  decide +kernel
def t126894 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t126894_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,0,9,6,2] [10] [] t126894 = true := by
  decide +kernel
def t126893 : CertTree := (.conflictDup 5 7 7 9)
theorem t126893_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,9,10,6,2] [] [] t126893 = true := by
  decide +kernel
def t126892 : CertTree := (.branch false t163414 [(2,t163415),(7,t163416)])
theorem t126892_ok : checkTreeNode 11 72 11 [1,3,0,10,5,7,9,0,6,2] [] [] t126892 = true := by
  dsimp only [t126892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163414_ok,t163415_ok,t163416_ok]
  decide +kernel
def t126891 : CertTree := (.branch false t163411 [(3,t163412),(7,t163413)])
theorem t126891_ok : checkTreeNode 11 72 11 [1,3,10,0,5,7,9,0,6,2] [] [] t126891 = true := by
  dsimp only [t126891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163411_ok,t163412_ok,t163413_ok]
  decide +kernel
def t126890 : CertTree := (.branch false t163407 [(2,t163408),(3,t163409),(7,t163410)])
theorem t126890_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,9,0,6,2] [10] [] t126890 = true := by
  dsimp only [t126890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163407_ok,t163408_ok,t163409_ok,t163410_ok]
  decide +kernel
def t126889 : CertTree := (.branch false t163404 [(2,t163405),(6,t163406)])
theorem t126889_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,10,6,2] [] [] t126889 = true := by
  dsimp only [t126889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163404_ok,t163405_ok,t163406_ok]
  decide +kernel
def t126888 : CertTree := (.branch false t163401 [(2,t163402),(7,t163403)])
theorem t126888_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,10,0,6,2] [] [] t126888 = true := by
  dsimp only [t126888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163401_ok,t163402_ok,t163403_ok]
  decide +kernel
def t126887 : CertTree := (.conflictDup 0 3 3 5)
theorem t126887_ok : checkTreeNode 11 72 11 [1,3,10,9,5,7,0,0,6,2] [] [] t126887 = true := by
  decide +kernel
def t126886 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t126886_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,0,6,2] [10] [] t126886 = true := by
  decide +kernel
def t126885 : CertTree := (.branch false t163398 [(2,t163399),(5,t163400)])
theorem t126885_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,10,9,6,2] [] [] t126885 = true := by
  dsimp only [t126885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163398_ok,t163399_ok,t163400_ok]
  decide +kernel
def t126884 : CertTree := (.conflictDup 4 6 7 9)
theorem t126884_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,0,9,6,2] [] [] t126884 = true := by
  decide +kernel
def t126883 : CertTree := (.conflictDup 2 4 7 10)
theorem t126883_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,0,9,6,2] [] [] t126883 = true := by
  decide +kernel
def t126882 : CertTree := (.branch false t163394 [(2,t163395),(5,t163396),(6,t163397)])
theorem t126882_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,0,9,6,2] [10] [] t126882 = true := by
  dsimp only [t126882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163394_ok,t163395_ok,t163396_ok,t163397_ok]
  decide +kernel
def t126881 : CertTree := (.branch false t163391 [(2,t163392),(5,t163393)])
theorem t126881_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,9,10,6,2] [] [] t126881 = true := by
  dsimp only [t126881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163391_ok,t163392_ok,t163393_ok]
  decide +kernel
def t126880 : CertTree := (.branch false t163388 [(2,t163389),(7,t163390)])
theorem t126880_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,9,0,6,2] [] [] t126880 = true := by
  dsimp only [t126880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163388_ok,t163389_ok,t163390_ok]
  decide +kernel
def t126879 : CertTree := (.branch false t163385 [(5,t163386),(7,t163387)])
theorem t126879_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,9,0,6,2] [] [] t126879 = true := by
  dsimp only [t126879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163385_ok,t163386_ok,t163387_ok]
  decide +kernel
def t126878 : CertTree := (.branch false t163381 [(2,t163382),(5,t163383),(7,t163384)])
theorem t126878_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,9,0,6,2] [10] [] t126878 = true := by
  dsimp only [t126878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163381_ok,t163382_ok,t163383_ok,t163384_ok]
  decide +kernel
def t126877 : CertTree := (.branch false t163378 [(2,t163379),(6,t163380)])
theorem t126877_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,10,6,2] [] [] t126877 = true := by
  dsimp only [t126877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163378_ok,t163379_ok,t163380_ok]
  decide +kernel
def t126876 : CertTree := (.branch false t163375 [(2,t163376),(7,t163377)])
theorem t126876_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,10,0,6,2] [] [] t126876 = true := by
  dsimp only [t126876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163375_ok,t163376_ok,t163377_ok]
  decide +kernel
def t126875 : CertTree := (.conflictDup 0 3 4 6)
theorem t126875_ok : checkTreeNode 11 72 11 [1,3,10,7,5,9,0,0,6,2] [] [] t126875 = true := by
  decide +kernel
def t126874 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t126874_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,0,6,2] [10] [] t126874 = true := by
  decide +kernel
def t87710 : CertTree := (.branch false t126927 [(2,t126928),(3,t126929),(5,t126930)])
theorem t87710_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,9,7,6,2] [] [] t87710 = true := by
  dsimp only [t87710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126927_ok,t126928_ok,t126929_ok,t126930_ok]
  decide +kernel
def t87709 : CertTree := (.branch false t126923 [(2,t126924),(3,t126925),(6,t126926)])
theorem t87709_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,0,7,6,2] [] [] t87709 = true := by
  dsimp only [t87709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126923_ok,t126924_ok,t126925_ok,t126926_ok]
  decide +kernel
def t87708 : CertTree := (.branch false t126919 [(2,t126920),(5,t126921),(6,t126922)])
theorem t87708_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,0,7,6,2] [] [] t87708 = true := by
  dsimp only [t87708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126919_ok,t126920_ok,t126921_ok,t126922_ok]
  decide +kernel
def t87707 : CertTree := (.conflictDup 0 3 7 9)
theorem t87707_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,0,7,6,2] [] [] t87707 = true := by
  decide +kernel
def t87706 : CertTree := (.dual 10001 [(1429,p 0x2678c628b24318818c2),(1428,p 0x1e68c628b1c318818c2),(2857,p 0x3c63182108)] [])
theorem t87706_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,0,7,6,2] [9] [] t87706 = true := by
  decide +kernel
def t87705 : CertTree := (.branch false t126915 [(2,t126916),(3,t126917),(5,t126918)])
theorem t87705_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,9,6,2] [] [] t87705 = true := by
  dsimp only [t87705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126915_ok,t126916_ok,t126917_ok,t126918_ok]
  decide +kernel
def t87704 : CertTree := (.branch false t126911 [(2,t126912),(3,t126913),(7,t126914)])
theorem t87704_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,7,0,6,2] [] [] t87704 = true := by
  dsimp only [t87704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126911_ok,t126912_ok,t126913_ok,t126914_ok]
  decide +kernel
def t87703 : CertTree := (.branch false t126907 [(2,t126908),(5,t126909),(7,t126910)])
theorem t87703_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,7,0,6,2] [] [] t87703 = true := by
  dsimp only [t87703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126907_ok,t126908_ok,t126909_ok,t126910_ok]
  decide +kernel
def t87702 : CertTree := (.branch false t126903 [(3,t126904),(5,t126905),(7,t126906)])
theorem t87702_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,7,0,6,2] [] [] t87702 = true := by
  dsimp only [t87702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126903_ok,t126904_ok,t126905_ok,t126906_ok]
  decide +kernel
def t87701 : CertTree := (.branch false t126898 [(2,t126899),(3,t126900),(5,t126901),(7,t126902)])
theorem t87701_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,0,6,2] [9] [] t87701 = true := by
  dsimp only [t87701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126898_ok,t126899_ok,t126900_ok,t126901_ok,t126902_ok]
  decide +kernel
def t87700 : CertTree := (.branch false t126894 [(2,t126895),(3,t126896),(6,t126897)])
theorem t87700_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,9,6,2] [] [] t87700 = true := by
  dsimp only [t87700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126894_ok,t126895_ok,t126896_ok,t126897_ok]
  decide +kernel
def t87699 : CertTree := (.branch false t126890 [(2,t126891),(3,t126892),(7,t126893)])
theorem t87699_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,9,0,6,2] [] [] t87699 = true := by
  dsimp only [t87699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126890_ok,t126891_ok,t126892_ok,t126893_ok]
  decide +kernel
def t87698 : CertTree := (.branch false t126886 [(2,t126887),(6,t126888),(7,t126889)])
theorem t87698_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,0,0,6,2] [] [] t87698 = true := by
  dsimp only [t87698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126886_ok,t126887_ok,t126888_ok,t126889_ok]
  decide +kernel
def t87697 : CertTree := (.conflictDup 1 3 4 6)
theorem t87697_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,0,0,6,2] [] [] t87697 = true := by
  decide +kernel
def t87696 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t87696_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,0,6,2] [9] [] t87696 = true := by
  decide +kernel
def t87695 : CertTree := (.branch false t126882 [(2,t126883),(5,t126884),(6,t126885)])
theorem t87695_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,9,6,2] [] [] t87695 = true := by
  dsimp only [t87695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126882_ok,t126883_ok,t126884_ok,t126885_ok]
  decide +kernel
def t87694 : CertTree := (.branch false t126878 [(2,t126879),(5,t126880),(7,t126881)])
theorem t87694_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,9,0,6,2] [] [] t87694 = true := by
  dsimp only [t87694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126878_ok,t126879_ok,t126880_ok,t126881_ok]
  decide +kernel
def t87693 : CertTree := (.branch false t126874 [(2,t126875),(6,t126876),(7,t126877)])
theorem t87693_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,0,0,6,2] [] [] t87693 = true := by
  dsimp only [t87693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126874_ok,t126875_ok,t126876_ok,t126877_ok]
  decide +kernel
def t87692 : CertTree := (.conflictDup 1 3 3 5)
theorem t87692_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,0,0,6,2] [] [] t87692 = true := by
  decide +kernel
def t87691 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t87691_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,0,6,2] [9] [] t87691 = true := by
  decide +kernel
def t52624 : CertTree := (.branch false t87706 [(2,t87707),(3,t87708),(5,t87709),(6,t87710)])
theorem t52624_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,7,6,2] [] [] t52624 = true := by
  dsimp only [t52624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87706_ok,t87707_ok,t87708_ok,t87709_ok,t87710_ok]
  decide +kernel
def t52623 : CertTree := (.branch false t87701 [(2,t87702),(3,t87703),(5,t87704),(7,t87705)])
theorem t52623_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,0,6,2] [] [] t52623 = true := by
  dsimp only [t52623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87701_ok,t87702_ok,t87703_ok,t87704_ok,t87705_ok]
  decide +kernel
def t52622 : CertTree := (.branch false t87696 [(2,t87697),(3,t87698),(6,t87699),(7,t87700)])
theorem t52622_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,0,0,6,2] [] [] t52622 = true := by
  dsimp only [t52622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87696_ok,t87697_ok,t87698_ok,t87699_ok,t87700_ok]
  decide +kernel
def t52621 : CertTree := (.branch false t87691 [(2,t87692),(5,t87693),(6,t87694),(7,t87695)])
theorem t52621_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,0,0,6,2] [] [] t52621 = true := by
  dsimp only [t52621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87691_ok,t87692_ok,t87693_ok,t87694_ok,t87695_ok]
  decide +kernel
def t26945 : CertTree := (.dual 1 [(1,p 0x44739c59218c6)] [])
theorem t26945_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,0,7,2] [6] [] t26945 = true := by
  decide +kernel
def t26944 : CertTree := (.dual 10000 [(1250,p 0x1529282241cc3cd24418820c2),(208,p 0x1529282241cc3cb1c318818c2),(625,p 0x1529282239cc34b1c318818c2),(834,p 0x52521ce7162108)] [])
theorem t26944_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,7,0,2] [6] [] t26944 = true := by
  decide +kernel
def t26943 : CertTree := (.dual 10002 [(714,p 0x1554a41c420c3cd24418820c2),(715,p 0x1554841c420c3cd24418820c2),(1428,p 0x54842069218c6)] [])
theorem t26943_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,7,0,0,2] [6] [] t26943 = true := by
  decide +kernel
def t26942 : CertTree := (.dual 4 [(1,p 0x155511ce60e728d24318818c2)] [])
theorem t26942_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,0,0,0,2] [6] [] t26942 = true := by
  decide +kernel
def t26941 : CertTree := (.dual 10002 [(1667,p 0x1555120e61e314824418820c2),(1666,p 0x1544739c294a)] [])
theorem t26941_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,0,0,0,2] [6] [] t26941 = true := by
  decide +kernel
def t26940 : CertTree := (.dual 8 [(1,p 0x1555520e61e68a41842082102),(1,p 0x5511ce71a2108)] [])
theorem t26940_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,0,0,0,2] [6] [] t26940 = true := by
  decide +kernel
def t26939 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f34518828c2),(2,p 0x2aaaa41cc3cd2c418820c2),(2,p 0x2aa9e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t26939_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,0,0,2] [7,6] [] t26939 = true := by
  decide +kernel
def t26938 : CertTree := (.advance 8 10 t52624)
theorem t26938_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,7,6,2] [] [] t26938 = true := by
  dsimp only [t26938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52624_ok]
  decide +kernel
def t26937 : CertTree := (.advance 8 10 t52623)
theorem t26937_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,7,0,6,2] [] [] t26937 = true := by
  dsimp only [t26937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52623_ok]
  decide +kernel
def t26936 : CertTree := (.advance 8 10 t52622)
theorem t26936_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,0,0,6,2] [] [] t26936 = true := by
  dsimp only [t26936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52622_ok]
  decide +kernel
def t26935 : CertTree := (.advance 8 10 t52621)
theorem t26935_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,0,0,6,2] [] [] t26935 = true := by
  dsimp only [t26935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52621_ok]
  decide +kernel
def t26934 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t26934_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,0,0,6,2] [] [] t26934 = true := by
  decide +kernel
def t26933 : CertTree := (.dual 1 [(1,p 0x44f18c61218c6)] [])
theorem t26933_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,0,6,2] [7] [] t26933 = true := by
  decide +kernel
def t11080 : CertTree := (.branch false t26939 [(2,t26940),(3,t26941),(4,t26942),(6,t26943),(7,t26944),(8,t26945)])
theorem t11080_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,0,0,2] [6] [] t11080 = true := by
  dsimp only [t11080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26939_ok,t26940_ok,t26941_ok,t26942_ok,t26943_ok,t26944_ok,t26945_ok]
  decide +kernel
def t11079 : CertTree := (.branch false t26933 [(2,t26934),(3,t26935),(5,t26936),(6,t26937),(7,t26938)])
theorem t11079_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,0,6,2] [] [] t11079 = true := by
  dsimp only [t11079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26933_ok,t26934_ok,t26935_ok,t26936_ok,t26937_ok,t26938_ok]
  decide +kernel
end Pure11L72
