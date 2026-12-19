import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227704 : CertTree := (.conflictDup 0 4 6 10)
theorem t227704_ok : checkTreeNode 11 72 16 [3,1,15,8,6,10,9,11,2,5] [12] [] t227704 = true := by
  decide +kernel
def t227703 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227703_ok : checkTreeNode 11 72 16 [3,1,0,8,6,10,9,11,2,5] [15,12] [] t227703 = true := by
  decide +kernel
def t224329 : CertTree := (.branch false t227703 [(2,t227704)])
theorem t224329_ok : checkTreeNode 11 72 15 [3,1,0,8,6,10,9,11,2,5] [12] [] t224329 = true := by
  dsimp only [t224329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227703_ok,t227704_ok]
  decide +kernel
def t224328 : CertTree := (.conflictDup 2 5 6 10)
theorem t224328_ok : checkTreeNode 11 72 15 [3,1,12,6,11,9,14,8,2,5] [] [] t224328 = true := by
  decide +kernel
def t224327 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t224327_ok : checkTreeNode 11 72 15 [3,1,12,6,11,9,0,8,2,5] [14] [] t224327 = true := by
  decide +kernel
def t216549 : CertTree := (.conflictDup 0 3 7 9)
theorem t216549_ok : checkTreeNode 11 72 14 [3,1,11,10,6,8,9,13,2,5] [] [] t216549 = true := by
  decide +kernel
def t216548 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216548_ok : checkTreeNode 11 72 14 [3,1,11,10,6,8,9,0,2,5] [13] [] t216548 = true := by
  decide +kernel
def t216547 : CertTree := (.advance 3 5 t224329)
theorem t216547_ok : checkTreeNode 11 72 14 [3,1,0,8,6,10,9,11,2,5] [12] [] t216547 = true := by
  dsimp only [t216547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224329_ok]
  decide +kernel
def t216546 : CertTree := (.conflictDup 2 4 6 9)
theorem t216546_ok : checkTreeNode 11 72 14 [3,1,13,6,12,11,9,8,2,5] [] [] t216546 = true := by
  decide +kernel
def t216545 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216545_ok : checkTreeNode 11 72 14 [3,1,0,6,12,11,9,8,2,5] [13] [] t216545 = true := by
  decide +kernel
def t216544 : CertTree := (.branch false t224327 [(6,t224328)])
theorem t216544_ok : checkTreeNode 11 72 14 [3,1,12,6,11,9,0,8,2,5] [] [] t216544 = true := by
  dsimp only [t216544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224327_ok,t224328_ok]
  decide +kernel
def t216543 : CertTree := (.conflictDup 1 5 6 10)
theorem t216543_ok : checkTreeNode 11 72 14 [3,1,13,6,8,10,12,9,2,5] [] [] t216543 = true := by
  decide +kernel
def t216542 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216542_ok : checkTreeNode 11 72 14 [3,1,0,6,8,10,12,9,2,5] [13] [] t216542 = true := by
  decide +kernel
def t200485 : CertTree := (.conflictDup 1 3 7 9)
theorem t200485_ok : checkTreeNode 11 72 13 [3,1,12,10,6,9,8,11,2,5] [] [] t200485 = true := by
  decide +kernel
def t200484 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t200484_ok : checkTreeNode 11 72 13 [3,1,0,10,6,9,8,11,2,5] [12] [] t200484 = true := by
  decide +kernel
def t200483 : CertTree := (.conflictDup 0 3 7 9)
theorem t200483_ok : checkTreeNode 11 72 13 [3,1,10,0,6,9,8,12,2,5] [] [] t200483 = true := by
  decide +kernel
def t200482 : CertTree := (.conflictDup 1 4 4 7)
theorem t200482_ok : checkTreeNode 11 72 13 [3,1,10,12,6,9,8,0,2,5] [] [] t200482 = true := by
  decide +kernel
def t200481 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t200481_ok : checkTreeNode 11 72 13 [3,1,10,0,6,9,8,0,2,5] [12] [] t200481 = true := by
  decide +kernel
def t200480 : CertTree := (.conflictDup 2 4 7 10)
theorem t200480_ok : checkTreeNode 11 72 13 [3,1,10,9,6,0,8,12,2,5] [] [] t200480 = true := by
  decide +kernel
def t200479 : CertTree := (.conflictDup 1 4 5 7)
theorem t200479_ok : checkTreeNode 11 72 13 [3,1,10,9,6,12,8,0,2,5] [] [] t200479 = true := by
  decide +kernel
def t200478 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200478_ok : checkTreeNode 11 72 13 [3,1,10,9,6,0,8,0,2,5] [12] [] t200478 = true := by
  decide +kernel
def t200477 : CertTree := (.conflictDup 5 7 7 10)
theorem t200477_ok : checkTreeNode 11 72 13 [3,1,9,0,6,11,8,12,2,5] [] [] t200477 = true := by
  decide +kernel
def t200476 : CertTree := (.conflictDup 0 4 4 7)
theorem t200476_ok : checkTreeNode 11 72 13 [3,1,9,12,6,11,8,0,2,5] [] [] t200476 = true := by
  decide +kernel
def t200475 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t200475_ok : checkTreeNode 11 72 13 [3,1,9,0,6,11,8,0,2,5] [12] [] t200475 = true := by
  decide +kernel
def t200474 : CertTree := (.conflictDup 1 5 6 10)
theorem t200474_ok : checkTreeNode 11 72 13 [3,1,9,11,6,0,8,12,2,5] [] [] t200474 = true := by
  decide +kernel
def t200473 : CertTree := (.conflictDup 2 4 5 7)
theorem t200473_ok : checkTreeNode 11 72 13 [3,1,9,11,6,12,8,0,2,5] [] [] t200473 = true := by
  decide +kernel
def t200472 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200472_ok : checkTreeNode 11 72 13 [3,1,9,11,6,0,8,0,2,5] [12] [] t200472 = true := by
  decide +kernel
def t200471 : CertTree := (.conflictDup 3 6 6 10)
theorem t200471_ok : checkTreeNode 11 72 13 [3,1,0,12,6,8,10,9,2,5] [] [] t200471 = true := by
  decide +kernel
def t200470 : CertTree := (.conflictDup 0 3 7 10)
theorem t200470_ok : checkTreeNode 11 72 13 [3,1,12,0,6,8,10,9,2,5] [] [] t200470 = true := by
  decide +kernel
def t200469 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t200469_ok : checkTreeNode 11 72 13 [3,1,0,0,6,8,10,9,2,5] [12] [] t200469 = true := by
  decide +kernel
def t200468 : CertTree := (.conflictDup 1 3 7 9)
theorem t200468_ok : checkTreeNode 11 72 13 [3,1,12,10,6,8,9,11,2,5] [] [] t200468 = true := by
  decide +kernel
def t200467 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t200467_ok : checkTreeNode 11 72 13 [3,1,0,10,6,8,9,11,2,5] [12] [] t200467 = true := by
  decide +kernel
def t200466 : CertTree := (.branch false t216548 [(7,t216549)])
theorem t200466_ok : checkTreeNode 11 72 13 [3,1,11,10,6,8,9,0,2,5] [] [] t200466 = true := by
  dsimp only [t200466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216548_ok,t216549_ok]
  decide +kernel
def t200465 : CertTree := (.conflictDup 3 6 6 10)
theorem t200465_ok : checkTreeNode 11 72 13 [3,1,0,8,6,12,10,9,2,5] [] [] t200465 = true := by
  decide +kernel
def t200464 : CertTree := (.conflictDup 0 3 7 10)
theorem t200464_ok : checkTreeNode 11 72 13 [3,1,12,8,6,0,10,9,2,5] [] [] t200464 = true := by
  decide +kernel
def t200463 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t200463_ok : checkTreeNode 11 72 13 [3,1,0,8,6,0,10,9,2,5] [12] [] t200463 = true := by
  decide +kernel
def t200462 : CertTree := (.conflictDup 1 3 7 9)
theorem t200462_ok : checkTreeNode 11 72 13 [3,1,12,8,6,10,9,11,2,5] [] [] t200462 = true := by
  decide +kernel
def t200461 : CertTree := (.advance 7 9 t216547)
theorem t200461_ok : checkTreeNode 11 72 13 [3,1,0,8,6,10,9,11,2,5] [12] [] t200461 = true := by
  dsimp only [t200461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216547_ok]
  decide +kernel
def t200460 : CertTree := (.branch false t216545 [(2,t216546)])
theorem t200460_ok : checkTreeNode 11 72 13 [3,1,0,6,12,11,9,8,2,5] [] [] t200460 = true := by
  dsimp only [t200460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216545_ok,t216546_ok]
  decide +kernel
def t200459 : CertTree := (.conflictDup 1 4 6 9)
theorem t200459_ok : checkTreeNode 11 72 13 [3,1,12,6,0,11,9,8,2,5] [] [] t200459 = true := by
  decide +kernel
def t200458 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200458_ok : checkTreeNode 11 72 13 [3,1,0,6,0,11,9,8,2,5] [12] [] t200458 = true := by
  decide +kernel
def t200457 : CertTree := (.conflictDup 4 6 6 9)
theorem t200457_ok : checkTreeNode 11 72 13 [3,1,0,6,12,9,11,8,2,5] [] [] t200457 = true := by
  decide +kernel
def t200456 : CertTree := (.conflictDup 1 4 6 8)
theorem t200456_ok : checkTreeNode 11 72 13 [3,1,12,6,0,9,11,8,2,5] [] [] t200456 = true := by
  decide +kernel
def t200455 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200455_ok : checkTreeNode 11 72 13 [3,1,0,6,0,9,11,8,2,5] [12] [] t200455 = true := by
  decide +kernel
def t200454 : CertTree := (.conflictDup 4 6 6 8)
theorem t200454_ok : checkTreeNode 11 72 13 [3,1,0,6,11,9,12,8,2,5] [] [] t200454 = true := by
  decide +kernel
def t200453 : CertTree := (.advance 1 3 t216544)
theorem t200453_ok : checkTreeNode 11 72 13 [3,1,12,6,11,9,0,8,2,5] [] [] t200453 = true := by
  dsimp only [t200453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216544_ok]
  decide +kernel
def t200452 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t200452_ok : checkTreeNode 11 72 13 [3,1,0,6,11,9,0,8,2,5] [12] [] t200452 = true := by
  decide +kernel
def t200451 : CertTree := (.conflictDup 3 5 5 7)
theorem t200451_ok : checkTreeNode 11 72 13 [3,1,0,6,12,10,8,9,2,5] [] [] t200451 = true := by
  decide +kernel
def t200450 : CertTree := (.conflictDup 0 3 7 10)
theorem t200450_ok : checkTreeNode 11 72 13 [3,1,12,6,0,10,8,9,2,5] [] [] t200450 = true := by
  decide +kernel
def t200449 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200449_ok : checkTreeNode 11 72 13 [3,1,0,6,0,10,8,9,2,5] [12] [] t200449 = true := by
  decide +kernel
def t200448 : CertTree := (.conflictDup 0 3 7 9)
theorem t200448_ok : checkTreeNode 11 72 13 [3,1,10,6,9,0,8,12,2,5] [] [] t200448 = true := by
  decide +kernel
def t200447 : CertTree := (.conflictDup 0 4 5 7)
theorem t200447_ok : checkTreeNode 11 72 13 [3,1,10,6,9,12,8,0,2,5] [] [] t200447 = true := by
  decide +kernel
def t200446 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200446_ok : checkTreeNode 11 72 13 [3,1,10,6,9,0,8,0,2,5] [12] [] t200446 = true := by
  decide +kernel
def t200445 : CertTree := (.conflictDup 3 6 6 10)
theorem t200445_ok : checkTreeNode 11 72 13 [3,1,0,6,12,8,10,9,2,5] [] [] t200445 = true := by
  decide +kernel
def t200444 : CertTree := (.conflictDup 0 3 7 10)
theorem t200444_ok : checkTreeNode 11 72 13 [3,1,12,6,0,8,10,9,2,5] [] [] t200444 = true := by
  decide +kernel
def t200443 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200443_ok : checkTreeNode 11 72 13 [3,1,0,6,0,8,10,9,2,5] [12] [] t200443 = true := by
  decide +kernel
def t200442 : CertTree := (.conflictDup 3 6 6 10)
theorem t200442_ok : checkTreeNode 11 72 13 [3,1,0,6,8,12,10,9,2,5] [] [] t200442 = true := by
  decide +kernel
def t200441 : CertTree := (.conflictDup 0 3 7 10)
theorem t200441_ok : checkTreeNode 11 72 13 [3,1,12,6,8,0,10,9,2,5] [] [] t200441 = true := by
  decide +kernel
def t200440 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t200440_ok : checkTreeNode 11 72 13 [3,1,0,6,8,0,10,9,2,5] [12] [] t200440 = true := by
  decide +kernel
def t200439 : CertTree := (.branch false t216542 [(2,t216543)])
theorem t200439_ok : checkTreeNode 11 72 13 [3,1,0,6,8,10,12,9,2,5] [] [] t200439 = true := by
  dsimp only [t200439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216542_ok,t216543_ok]
  decide +kernel
def t200438 : CertTree := (.conflictDup 0 3 7 10)
theorem t200438_ok : checkTreeNode 11 72 13 [3,1,12,6,8,10,0,9,2,5] [] [] t200438 = true := by
  decide +kernel
def t200437 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t200437_ok : checkTreeNode 11 72 13 [3,1,0,6,8,10,0,9,2,5] [12] [] t200437 = true := by
  decide +kernel
def t173611 : CertTree := (.conflictDup 4 6 6 8)
theorem t173611_ok : checkTreeNode 11 72 12 [3,1,0,0,6,11,9,8,2,5] [] [] t173611 = true := by
  decide +kernel
def t173610 : CertTree := (.conflictDup 3 5 6 8)
theorem t173610_ok : checkTreeNode 11 72 12 [3,1,0,11,6,0,9,8,2,5] [] [] t173610 = true := by
  decide +kernel
def t173609 : CertTree := (.conflictDup 0 3 7 10)
theorem t173609_ok : checkTreeNode 11 72 12 [3,1,11,0,6,0,9,8,2,5] [] [] t173609 = true := by
  decide +kernel
def t173608 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t173608_ok : checkTreeNode 11 72 12 [3,1,0,0,6,0,9,8,2,5] [11] [] t173608 = true := by
  decide +kernel
def t173607 : CertTree := (.branch false t200484 [(2,t200485)])
theorem t173607_ok : checkTreeNode 11 72 12 [3,1,0,10,6,9,8,11,2,5] [] [] t173607 = true := by
  dsimp only [t173607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200484_ok,t200485_ok]
  decide +kernel
def t173606 : CertTree := (.conflictDup 0 3 4 6)
theorem t173606_ok : checkTreeNode 11 72 12 [3,1,11,10,6,9,8,0,2,5] [] [] t173606 = true := by
  decide +kernel
def t173605 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173605_ok : checkTreeNode 11 72 12 [3,1,0,10,6,9,8,0,2,5] [11] [] t173605 = true := by
  decide +kernel
def t173604 : CertTree := (.branch false t200481 [(3,t200482),(7,t200483)])
theorem t173604_ok : checkTreeNode 11 72 12 [3,1,10,0,6,9,8,0,2,5] [] [] t173604 = true := by
  dsimp only [t173604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200481_ok,t200482_ok,t200483_ok]
  decide +kernel
def t173603 : CertTree := (.conflictDup 4 6 7 10)
theorem t173603_ok : checkTreeNode 11 72 12 [3,1,0,9,6,11,8,10,2,5] [] [] t173603 = true := by
  decide +kernel
def t173602 : CertTree := (.conflictDup 1 3 7 9)
theorem t173602_ok : checkTreeNode 11 72 12 [3,1,11,9,6,0,8,10,2,5] [] [] t173602 = true := by
  decide +kernel
def t173601 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173601_ok : checkTreeNode 11 72 12 [3,1,0,9,6,0,8,10,2,5] [11] [] t173601 = true := by
  decide +kernel
def t173600 : CertTree := (.conflictDup 5 7 7 10)
theorem t173600_ok : checkTreeNode 11 72 12 [3,1,0,9,6,10,8,11,2,5] [] [] t173600 = true := by
  decide +kernel
def t173599 : CertTree := (.conflictDup 0 4 4 7)
theorem t173599_ok : checkTreeNode 11 72 12 [3,1,11,9,6,10,8,0,2,5] [] [] t173599 = true := by
  decide +kernel
def t173598 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173598_ok : checkTreeNode 11 72 12 [3,1,0,9,6,10,8,0,2,5] [11] [] t173598 = true := by
  decide +kernel
def t173597 : CertTree := (.branch false t200478 [(5,t200479),(7,t200480)])
theorem t173597_ok : checkTreeNode 11 72 12 [3,1,10,9,6,0,8,0,2,5] [] [] t173597 = true := by
  dsimp only [t173597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200478_ok,t200479_ok,t200480_ok]
  decide +kernel
def t173596 : CertTree := (.conflictDup 0 3 7 9)
theorem t173596_ok : checkTreeNode 11 72 12 [3,1,9,0,6,0,8,11,2,5] [] [] t173596 = true := by
  decide +kernel
def t173595 : CertTree := (.branch false t200475 [(3,t200476),(7,t200477)])
theorem t173595_ok : checkTreeNode 11 72 12 [3,1,9,0,6,11,8,0,2,5] [] [] t173595 = true := by
  dsimp only [t173595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200475_ok,t200476_ok,t200477_ok]
  decide +kernel
def t173594 : CertTree := (.branch false t200472 [(5,t200473),(7,t200474)])
theorem t173594_ok : checkTreeNode 11 72 12 [3,1,9,11,6,0,8,0,2,5] [] [] t173594 = true := by
  dsimp only [t173594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200472_ok,t200473_ok,t200474_ok]
  decide +kernel
def t173593 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t173593_ok : checkTreeNode 11 72 12 [3,1,9,0,6,0,8,0,2,5] [11] [] t173593 = true := by
  decide +kernel
def t173592 : CertTree := (.branch false t200469 [(2,t200470),(3,t200471)])
theorem t173592_ok : checkTreeNode 11 72 12 [3,1,0,0,6,8,10,9,2,5] [] [] t173592 = true := by
  dsimp only [t173592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200469_ok,t200470_ok,t200471_ok]
  decide +kernel
def t173591 : CertTree := (.branch false t200467 [(2,t200468)])
theorem t173591_ok : checkTreeNode 11 72 12 [3,1,0,10,6,8,9,11,2,5] [] [] t173591 = true := by
  dsimp only [t173591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200467_ok,t200468_ok]
  decide +kernel
def t173590 : CertTree := (.advance 1 3 t200466)
theorem t173590_ok : checkTreeNode 11 72 12 [3,1,11,10,6,8,9,0,2,5] [] [] t173590 = true := by
  dsimp only [t173590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200466_ok]
  decide +kernel
def t173589 : CertTree := (.dual 10000 [(1667,p 0x2a420e1c318818c2),(1666,p 0x4a101c318818c2)] [])
theorem t173589_ok : checkTreeNode 11 72 12 [3,1,0,10,6,8,9,0,2,5] [11] [] t173589 = true := by
  decide +kernel
def t173588 : CertTree := (.conflictDup 3 6 6 9)
theorem t173588_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,11,10,2,5] [] [] t173588 = true := by
  decide +kernel
def t173587 : CertTree := (.conflictDup 1 3 7 9)
theorem t173587_ok : checkTreeNode 11 72 12 [3,1,11,9,6,8,0,10,2,5] [] [] t173587 = true := by
  decide +kernel
def t173586 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t173586_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,0,10,2,5] [11] [] t173586 = true := by
  decide +kernel
def t173585 : CertTree := (.conflictDup 5 7 7 10)
theorem t173585_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,10,11,2,5] [] [] t173585 = true := by
  decide +kernel
def t173584 : CertTree := (.conflictDup 0 4 4 7)
theorem t173584_ok : checkTreeNode 11 72 12 [3,1,11,9,6,8,10,0,2,5] [] [] t173584 = true := by
  decide +kernel
def t173583 : CertTree := (.dual 10000 [(1667,p 0x2a420e1c318818c2),(1666,p 0x4a101c318818c2)] [])
theorem t173583_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,10,0,2,5] [11] [] t173583 = true := by
  decide +kernel
def t173582 : CertTree := (.branch false t200463 [(2,t200464),(5,t200465)])
theorem t173582_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,10,9,2,5] [] [] t173582 = true := by
  dsimp only [t173582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200463_ok,t200464_ok,t200465_ok]
  decide +kernel
def t173581 : CertTree := (.conflictDup 4 6 7 10)
theorem t173581_ok : checkTreeNode 11 72 12 [3,1,0,8,6,11,9,10,2,5] [] [] t173581 = true := by
  decide +kernel
def t173580 : CertTree := (.conflictDup 1 3 7 9)
theorem t173580_ok : checkTreeNode 11 72 12 [3,1,11,8,6,0,9,10,2,5] [] [] t173580 = true := by
  decide +kernel
def t173579 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173579_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,9,10,2,5] [11] [] t173579 = true := by
  decide +kernel
def t173578 : CertTree := (.branch false t200461 [(2,t200462)])
theorem t173578_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,9,11,2,5] [] [] t173578 = true := by
  dsimp only [t173578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200461_ok,t200462_ok]
  decide +kernel
def t173577 : CertTree := (.conflictDup 2 4 5 7)
theorem t173577_ok : checkTreeNode 11 72 12 [3,1,11,8,6,10,9,0,2,5] [] [] t173577 = true := by
  decide +kernel
def t173576 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t173576_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,9,0,2,5] [11] [] t173576 = true := by
  decide +kernel
def t173575 : CertTree := (.conflictDup 3 6 6 9)
theorem t173575_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,11,10,2,5] [] [] t173575 = true := by
  decide +kernel
def t173574 : CertTree := (.conflictDup 1 3 7 9)
theorem t173574_ok : checkTreeNode 11 72 12 [3,1,11,8,6,9,0,10,2,5] [] [] t173574 = true := by
  decide +kernel
def t173573 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t173573_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,0,10,2,5] [11] [] t173573 = true := by
  decide +kernel
def t173572 : CertTree := (.conflictDup 3 6 6 9)
theorem t173572_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,10,11,2,5] [] [] t173572 = true := by
  decide +kernel
def t173571 : CertTree := (.conflictDup 2 4 5 7)
theorem t173571_ok : checkTreeNode 11 72 12 [3,1,11,8,6,9,10,0,2,5] [] [] t173571 = true := by
  decide +kernel
def t173570 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t173570_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,10,0,2,5] [11] [] t173570 = true := by
  decide +kernel
def t173569 : CertTree := (.branch false t200458 [(2,t200459),(4,t200460)])
theorem t173569_ok : checkTreeNode 11 72 12 [3,1,0,6,0,11,9,8,2,5] [] [] t173569 = true := by
  dsimp only [t173569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200458_ok,t200459_ok,t200460_ok]
  decide +kernel
def t173568 : CertTree := (.conflictDup 3 5 6 8)
theorem t173568_ok : checkTreeNode 11 72 12 [3,1,0,6,11,0,9,8,2,5] [] [] t173568 = true := by
  decide +kernel
def t173567 : CertTree := (.conflictDup 0 3 7 10)
theorem t173567_ok : checkTreeNode 11 72 12 [3,1,11,6,0,0,9,8,2,5] [] [] t173567 = true := by
  decide +kernel
def t173566 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t173566_ok : checkTreeNode 11 72 12 [3,1,0,6,0,0,9,8,2,5] [11] [] t173566 = true := by
  decide +kernel
def t173565 : CertTree := (.branch false t200455 [(2,t200456),(4,t200457)])
theorem t173565_ok : checkTreeNode 11 72 12 [3,1,0,6,0,9,11,8,2,5] [] [] t173565 = true := by
  dsimp only [t173565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200455_ok,t200456_ok,t200457_ok]
  decide +kernel
def t173564 : CertTree := (.branch false t200452 [(2,t200453),(6,t200454)])
theorem t173564_ok : checkTreeNode 11 72 12 [3,1,0,6,11,9,0,8,2,5] [] [] t173564 = true := by
  dsimp only [t173564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200452_ok,t200453_ok,t200454_ok]
  decide +kernel
def t173563 : CertTree := (.conflictDup 0 3 7 10)
theorem t173563_ok : checkTreeNode 11 72 12 [3,1,11,6,0,9,0,8,2,5] [] [] t173563 = true := by
  decide +kernel
def t173562 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173562_ok : checkTreeNode 11 72 12 [3,1,0,6,0,9,0,8,2,5] [11] [] t173562 = true := by
  decide +kernel
def t173561 : CertTree := (.branch false t200449 [(2,t200450),(4,t200451)])
theorem t173561_ok : checkTreeNode 11 72 12 [3,1,0,6,0,10,8,9,2,5] [] [] t173561 = true := by
  dsimp only [t173561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200449_ok,t200450_ok,t200451_ok]
  decide +kernel
def t173560 : CertTree := (.conflictDup 4 6 6 8)
theorem t173560_ok : checkTreeNode 11 72 12 [3,1,0,6,10,9,8,11,2,5] [] [] t173560 = true := by
  decide +kernel
def t173559 : CertTree := (.conflictDup 2 4 5 7)
theorem t173559_ok : checkTreeNode 11 72 12 [3,1,11,6,10,9,8,0,2,5] [] [] t173559 = true := by
  decide +kernel
def t173558 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t173558_ok : checkTreeNode 11 72 12 [3,1,0,6,10,9,8,0,2,5] [11] [] t173558 = true := by
  decide +kernel
def t173557 : CertTree := (.conflictDup 4 6 6 9)
theorem t173557_ok : checkTreeNode 11 72 12 [3,1,0,6,9,11,8,10,2,5] [] [] t173557 = true := by
  decide +kernel
def t173556 : CertTree := (.conflictDup 2 4 7 10)
theorem t173556_ok : checkTreeNode 11 72 12 [3,1,11,6,9,0,8,10,2,5] [] [] t173556 = true := by
  decide +kernel
def t173555 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173555_ok : checkTreeNode 11 72 12 [3,1,0,6,9,0,8,10,2,5] [11] [] t173555 = true := by
  decide +kernel
def t173554 : CertTree := (.conflictDup 5 7 7 10)
theorem t173554_ok : checkTreeNode 11 72 12 [3,1,0,6,9,10,8,11,2,5] [] [] t173554 = true := by
  decide +kernel
def t173553 : CertTree := (.conflictDup 1 4 5 7)
theorem t173553_ok : checkTreeNode 11 72 12 [3,1,11,6,9,10,8,0,2,5] [] [] t173553 = true := by
  decide +kernel
def t173552 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t173552_ok : checkTreeNode 11 72 12 [3,1,0,6,9,10,8,0,2,5] [11] [] t173552 = true := by
  decide +kernel
def t173551 : CertTree := (.branch false t200446 [(5,t200447),(7,t200448)])
theorem t173551_ok : checkTreeNode 11 72 12 [3,1,10,6,9,0,8,0,2,5] [] [] t173551 = true := by
  dsimp only [t173551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200446_ok,t200447_ok,t200448_ok]
  decide +kernel
def t173550 : CertTree := (.branch false t200443 [(2,t200444),(4,t200445)])
theorem t173550_ok : checkTreeNode 11 72 12 [3,1,0,6,0,8,10,9,2,5] [] [] t173550 = true := by
  dsimp only [t173550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200443_ok,t200444_ok,t200445_ok]
  decide +kernel
def t173549 : CertTree := (.conflictDup 4 6 7 10)
theorem t173549_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,9,11,2,5] [] [] t173549 = true := by
  decide +kernel
def t173548 : CertTree := (.conflictDup 2 4 5 7)
theorem t173548_ok : checkTreeNode 11 72 12 [3,1,11,6,10,8,9,0,2,5] [] [] t173548 = true := by
  decide +kernel
def t173547 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t173547_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,9,0,2,5] [11] [] t173547 = true := by
  decide +kernel
def t173546 : CertTree := (.conflictDup 5 7 7 10)
theorem t173546_ok : checkTreeNode 11 72 12 [3,1,0,6,9,8,10,11,2,5] [] [] t173546 = true := by
  decide +kernel
def t173545 : CertTree := (.conflictDup 1 4 5 7)
theorem t173545_ok : checkTreeNode 11 72 12 [3,1,11,6,9,8,10,0,2,5] [] [] t173545 = true := by
  decide +kernel
def t173544 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t173544_ok : checkTreeNode 11 72 12 [3,1,0,6,9,8,10,0,2,5] [11] [] t173544 = true := by
  decide +kernel
def t173543 : CertTree := (.branch false t200440 [(2,t200441),(5,t200442)])
theorem t173543_ok : checkTreeNode 11 72 12 [3,1,0,6,8,0,10,9,2,5] [] [] t173543 = true := by
  dsimp only [t173543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200440_ok,t200441_ok,t200442_ok]
  decide +kernel
def t173542 : CertTree := (.branch false t200437 [(2,t200438),(6,t200439)])
theorem t173542_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,0,9,2,5] [] [] t173542 = true := by
  dsimp only [t173542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200437_ok,t200438_ok,t200439_ok]
  decide +kernel
def t173541 : CertTree := (.conflictDup 4 6 6 8)
theorem t173541_ok : checkTreeNode 11 72 12 [3,1,0,6,8,11,9,10,2,5] [] [] t173541 = true := by
  decide +kernel
def t173540 : CertTree := (.conflictDup 2 4 7 10)
theorem t173540_ok : checkTreeNode 11 72 12 [3,1,11,6,8,0,9,10,2,5] [] [] t173540 = true := by
  decide +kernel
def t173539 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173539_ok : checkTreeNode 11 72 12 [3,1,0,6,8,0,9,10,2,5] [11] [] t173539 = true := by
  decide +kernel
def t173538 : CertTree := (.conflictDup 4 6 7 10)
theorem t173538_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,9,11,2,5] [] [] t173538 = true := by
  decide +kernel
def t173537 : CertTree := (.conflictDup 1 4 4 6)
theorem t173537_ok : checkTreeNode 11 72 12 [3,1,11,6,8,10,9,0,2,5] [] [] t173537 = true := by
  decide +kernel
def t173536 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t173536_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,9,0,2,5] [11] [] t173536 = true := by
  decide +kernel
def t173535 : CertTree := (.conflictDup 3 6 6 9)
theorem t173535_ok : checkTreeNode 11 72 12 [3,1,0,6,8,9,10,11,2,5] [] [] t173535 = true := by
  decide +kernel
def t173534 : CertTree := (.conflictDup 2 4 4 6)
theorem t173534_ok : checkTreeNode 11 72 12 [3,1,11,6,8,9,10,0,2,5] [] [] t173534 = true := by
  decide +kernel
def t173533 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t173533_ok : checkTreeNode 11 72 12 [3,1,0,6,8,9,10,0,2,5] [11] [] t173533 = true := by
  decide +kernel
def t138928 : CertTree := (.branch false t173608 [(2,t173609),(3,t173610),(5,t173611)])
theorem t138928_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,9,8,2,5] [] [] t138928 = true := by
  dsimp only [t138928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173608_ok,t173609_ok,t173610_ok,t173611_ok]
  decide +kernel
def t138927 : CertTree := (.conflictDup 4 6 7 10)
theorem t138927_ok : checkTreeNode 11 72 11 [3,1,0,0,6,10,8,9,2,5] [] [] t138927 = true := by
  decide +kernel
def t138926 : CertTree := (.conflictDup 3 5 7 10)
theorem t138926_ok : checkTreeNode 11 72 11 [3,1,0,10,6,0,8,9,2,5] [] [] t138926 = true := by
  decide +kernel
def t138925 : CertTree := (.conflictDup 1 3 7 9)
theorem t138925_ok : checkTreeNode 11 72 11 [3,1,10,0,6,0,8,9,2,5] [] [] t138925 = true := by
  decide +kernel
def t138924 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138924_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,8,9,2,5] [10] [] t138924 = true := by
  decide +kernel
def t138923 : CertTree := (.conflictDup 5 7 7 10)
theorem t138923_ok : checkTreeNode 11 72 11 [3,1,0,0,6,9,8,10,2,5] [] [] t138923 = true := by
  decide +kernel
def t138922 : CertTree := (.branch false t173605 [(2,t173606),(7,t173607)])
theorem t138922_ok : checkTreeNode 11 72 11 [3,1,0,10,6,9,8,0,2,5] [] [] t138922 = true := by
  dsimp only [t138922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173605_ok,t173606_ok,t173607_ok]
  decide +kernel
def t138921 : CertTree := (.advance 1 3 t173604)
theorem t138921_ok : checkTreeNode 11 72 11 [3,1,10,0,6,9,8,0,2,5] [] [] t138921 = true := by
  dsimp only [t138921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173604_ok]
  decide +kernel
def t138920 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138920_ok : checkTreeNode 11 72 11 [3,1,0,0,6,9,8,0,2,5] [10] [] t138920 = true := by
  decide +kernel
def t138919 : CertTree := (.branch false t173601 [(2,t173602),(5,t173603)])
theorem t138919_ok : checkTreeNode 11 72 11 [3,1,0,9,6,0,8,10,2,5] [] [] t138919 = true := by
  dsimp only [t138919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173601_ok,t173602_ok,t173603_ok]
  decide +kernel
def t138918 : CertTree := (.branch false t173598 [(2,t173599),(7,t173600)])
theorem t138918_ok : checkTreeNode 11 72 11 [3,1,0,9,6,10,8,0,2,5] [] [] t138918 = true := by
  dsimp only [t138918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173598_ok,t173599_ok,t173600_ok]
  decide +kernel
def t138917 : CertTree := (.advance 1 3 t173597)
theorem t138917_ok : checkTreeNode 11 72 11 [3,1,10,9,6,0,8,0,2,5] [] [] t138917 = true := by
  dsimp only [t138917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173597_ok]
  decide +kernel
def t138916 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138916_ok : checkTreeNode 11 72 11 [3,1,0,9,6,0,8,0,2,5] [10] [] t138916 = true := by
  decide +kernel
def t138915 : CertTree := (.branch false t173593 [(3,t173594),(5,t173595),(7,t173596)])
theorem t138915_ok : checkTreeNode 11 72 11 [3,1,9,0,6,0,8,0,2,5] [] [] t138915 = true := by
  dsimp only [t138915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173593_ok,t173594_ok,t173595_ok,t173596_ok]
  decide +kernel
def t138914 : CertTree := (.advance 7 9 t173592)
theorem t138914_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,10,9,2,5] [] [] t138914 = true := by
  dsimp only [t138914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173592_ok]
  decide +kernel
def t138913 : CertTree := (.conflictDup 3 5 7 10)
theorem t138913_ok : checkTreeNode 11 72 11 [3,1,0,10,6,8,0,9,2,5] [] [] t138913 = true := by
  decide +kernel
def t138912 : CertTree := (.conflictDup 1 3 7 9)
theorem t138912_ok : checkTreeNode 11 72 11 [3,1,10,0,6,8,0,9,2,5] [] [] t138912 = true := by
  decide +kernel
def t138911 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138911_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,0,9,2,5] [10] [] t138911 = true := by
  decide +kernel
def t138910 : CertTree := (.conflictDup 5 7 7 10)
theorem t138910_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,9,10,2,5] [] [] t138910 = true := by
  decide +kernel
def t138909 : CertTree := (.branch false t173589 [(2,t173590),(7,t173591)])
theorem t138909_ok : checkTreeNode 11 72 11 [3,1,0,10,6,8,9,0,2,5] [] [] t138909 = true := by
  dsimp only [t138909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173589_ok,t173590_ok,t173591_ok]
  decide +kernel
def t138908 : CertTree := (.conflictDup 0 3 4 6)
theorem t138908_ok : checkTreeNode 11 72 11 [3,1,10,0,6,8,9,0,2,5] [] [] t138908 = true := by
  decide +kernel
def t138907 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138907_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,9,0,2,5] [10] [] t138907 = true := by
  decide +kernel
def t138906 : CertTree := (.branch false t173586 [(2,t173587),(6,t173588)])
theorem t138906_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,0,10,2,5] [] [] t138906 = true := by
  dsimp only [t138906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173586_ok,t173587_ok,t173588_ok]
  decide +kernel
def t138905 : CertTree := (.branch false t173583 [(2,t173584),(7,t173585)])
theorem t138905_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,10,0,2,5] [] [] t138905 = true := by
  dsimp only [t138905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173583_ok,t173584_ok,t173585_ok]
  decide +kernel
def t138904 : CertTree := (.conflictDup 0 3 4 6)
theorem t138904_ok : checkTreeNode 11 72 11 [3,1,10,9,6,8,0,0,2,5] [] [] t138904 = true := by
  decide +kernel
def t138903 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138903_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,0,0,2,5] [10] [] t138903 = true := by
  decide +kernel
def t138902 : CertTree := (.advance 7 9 t173582)
theorem t138902_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,10,9,2,5] [] [] t138902 = true := by
  dsimp only [t138902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173582_ok]
  decide +kernel
def t138901 : CertTree := (.conflictDup 4 6 7 10)
theorem t138901_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,0,9,2,5] [] [] t138901 = true := by
  decide +kernel
def t138900 : CertTree := (.conflictDup 1 3 7 9)
theorem t138900_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,0,9,2,5] [] [] t138900 = true := by
  decide +kernel
def t138899 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138899_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,0,9,2,5] [10] [] t138899 = true := by
  decide +kernel
def t138898 : CertTree := (.branch false t173579 [(2,t173580),(5,t173581)])
theorem t138898_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,9,10,2,5] [] [] t138898 = true := by
  dsimp only [t138898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173579_ok,t173580_ok,t173581_ok]
  decide +kernel
def t138897 : CertTree := (.branch false t173576 [(2,t173577),(7,t173578)])
theorem t138897_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,9,0,2,5] [] [] t138897 = true := by
  dsimp only [t138897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173576_ok,t173577_ok,t173578_ok]
  decide +kernel
def t138896 : CertTree := (.conflictDup 0 3 3 5)
theorem t138896_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,9,0,2,5] [] [] t138896 = true := by
  decide +kernel
def t138895 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138895_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,9,0,2,5] [10] [] t138895 = true := by
  decide +kernel
def t138894 : CertTree := (.branch false t173573 [(2,t173574),(6,t173575)])
theorem t138894_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,0,10,2,5] [] [] t138894 = true := by
  dsimp only [t138894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173573_ok,t173574_ok,t173575_ok]
  decide +kernel
def t138893 : CertTree := (.branch false t173570 [(2,t173571),(7,t173572)])
theorem t138893_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,10,0,2,5] [] [] t138893 = true := by
  dsimp only [t138893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173570_ok,t173571_ok,t173572_ok]
  decide +kernel
def t138892 : CertTree := (.conflictDup 0 3 3 5)
theorem t138892_ok : checkTreeNode 11 72 11 [3,1,10,8,6,9,0,0,2,5] [] [] t138892 = true := by
  decide +kernel
def t138891 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138891_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,0,0,2,5] [10] [] t138891 = true := by
  decide +kernel
def t138890 : CertTree := (.branch false t173566 [(2,t173567),(4,t173568),(5,t173569)])
theorem t138890_ok : checkTreeNode 11 72 11 [3,1,0,6,0,0,9,8,2,5] [] [] t138890 = true := by
  dsimp only [t138890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173566_ok,t173567_ok,t173568_ok,t173569_ok]
  decide +kernel
def t138889 : CertTree := (.branch false t173562 [(2,t173563),(4,t173564),(6,t173565)])
theorem t138889_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,0,8,2,5] [] [] t138889 = true := by
  dsimp only [t138889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173562_ok,t173563_ok,t173564_ok,t173565_ok]
  decide +kernel
def t138888 : CertTree := (.advance 7 9 t173561)
theorem t138888_ok : checkTreeNode 11 72 11 [3,1,0,6,0,10,8,9,2,5] [] [] t138888 = true := by
  dsimp only [t138888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173561_ok]
  decide +kernel
def t138887 : CertTree := (.conflictDup 3 5 7 10)
theorem t138887_ok : checkTreeNode 11 72 11 [3,1,0,6,10,0,8,9,2,5] [] [] t138887 = true := by
  decide +kernel
def t138886 : CertTree := (.conflictDup 2 4 7 10)
theorem t138886_ok : checkTreeNode 11 72 11 [3,1,10,6,0,0,8,9,2,5] [] [] t138886 = true := by
  decide +kernel
def t138885 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t138885_ok : checkTreeNode 11 72 11 [3,1,0,6,0,0,8,9,2,5] [10] [] t138885 = true := by
  decide +kernel
def t138884 : CertTree := (.conflictDup 5 7 7 10)
theorem t138884_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,8,10,2,5] [] [] t138884 = true := by
  decide +kernel
def t138883 : CertTree := (.branch false t173558 [(2,t173559),(7,t173560)])
theorem t138883_ok : checkTreeNode 11 72 11 [3,1,0,6,10,9,8,0,2,5] [] [] t138883 = true := by
  dsimp only [t138883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173558_ok,t173559_ok,t173560_ok]
  decide +kernel
def t138882 : CertTree := (.conflictDup 1 4 5 7)
theorem t138882_ok : checkTreeNode 11 72 11 [3,1,10,6,0,9,8,0,2,5] [] [] t138882 = true := by
  decide +kernel
def t138881 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138881_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,8,0,2,5] [10] [] t138881 = true := by
  decide +kernel
def t138880 : CertTree := (.branch false t173555 [(2,t173556),(5,t173557)])
theorem t138880_ok : checkTreeNode 11 72 11 [3,1,0,6,9,0,8,10,2,5] [] [] t138880 = true := by
  dsimp only [t138880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173555_ok,t173556_ok,t173557_ok]
  decide +kernel
def t138879 : CertTree := (.branch false t173552 [(2,t173553),(7,t173554)])
theorem t138879_ok : checkTreeNode 11 72 11 [3,1,0,6,9,10,8,0,2,5] [] [] t138879 = true := by
  dsimp only [t138879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173552_ok,t173553_ok,t173554_ok]
  decide +kernel
def t138878 : CertTree := (.advance 1 3 t173551)
theorem t138878_ok : checkTreeNode 11 72 11 [3,1,10,6,9,0,8,0,2,5] [] [] t138878 = true := by
  dsimp only [t138878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173551_ok]
  decide +kernel
def t138877 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138877_ok : checkTreeNode 11 72 11 [3,1,0,6,9,0,8,0,2,5] [10] [] t138877 = true := by
  decide +kernel
def t138876 : CertTree := (.advance 7 9 t173550)
theorem t138876_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,10,9,2,5] [] [] t138876 = true := by
  dsimp only [t138876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173550_ok]
  decide +kernel
def t138875 : CertTree := (.conflictDup 3 5 7 10)
theorem t138875_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,0,9,2,5] [] [] t138875 = true := by
  decide +kernel
def t138874 : CertTree := (.conflictDup 2 4 7 10)
theorem t138874_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,0,9,2,5] [] [] t138874 = true := by
  decide +kernel
def t138873 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138873_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,0,9,2,5] [10] [] t138873 = true := by
  decide +kernel
def t138872 : CertTree := (.conflictDup 5 7 7 10)
theorem t138872_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,9,10,2,5] [] [] t138872 = true := by
  decide +kernel
def t138871 : CertTree := (.branch false t173547 [(2,t173548),(7,t173549)])
theorem t138871_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,9,0,2,5] [] [] t138871 = true := by
  dsimp only [t138871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173547_ok,t173548_ok,t173549_ok]
  decide +kernel
def t138870 : CertTree := (.conflictDup 1 4 5 7)
theorem t138870_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,9,0,2,5] [] [] t138870 = true := by
  decide +kernel
def t138869 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138869_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,9,0,2,5] [10] [] t138869 = true := by
  decide +kernel
def t138868 : CertTree := (.conflictDup 4 6 7 10)
theorem t138868_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,0,10,2,5] [] [] t138868 = true := by
  decide +kernel
def t138867 : CertTree := (.branch false t173544 [(2,t173545),(7,t173546)])
theorem t138867_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,10,0,2,5] [] [] t138867 = true := by
  dsimp only [t138867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173544_ok,t173545_ok,t173546_ok]
  decide +kernel
def t138866 : CertTree := (.conflictDup 1 4 4 6)
theorem t138866_ok : checkTreeNode 11 72 11 [3,1,10,6,9,8,0,0,2,5] [] [] t138866 = true := by
  decide +kernel
def t138865 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138865_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,0,0,2,5] [10] [] t138865 = true := by
  decide +kernel
def t138864 : CertTree := (.advance 7 9 t173543)
theorem t138864_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,10,9,2,5] [] [] t138864 = true := by
  dsimp only [t138864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173543_ok]
  decide +kernel
def t138863 : CertTree := (.advance 7 9 t173542)
theorem t138863_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,0,9,2,5] [] [] t138863 = true := by
  dsimp only [t138863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173542_ok]
  decide +kernel
def t138862 : CertTree := (.conflictDup 2 4 7 10)
theorem t138862_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,0,9,2,5] [] [] t138862 = true := by
  decide +kernel
def t138861 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138861_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,0,9,2,5] [10] [] t138861 = true := by
  decide +kernel
def t138860 : CertTree := (.branch false t173539 [(2,t173540),(5,t173541)])
theorem t138860_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,9,10,2,5] [] [] t138860 = true := by
  dsimp only [t138860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173539_ok,t173540_ok,t173541_ok]
  decide +kernel
def t138859 : CertTree := (.branch false t173536 [(2,t173537),(7,t173538)])
theorem t138859_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,9,0,2,5] [] [] t138859 = true := by
  dsimp only [t138859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173536_ok,t173537_ok,t173538_ok]
  decide +kernel
def t138858 : CertTree := (.conflictDup 0 3 3 5)
theorem t138858_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,9,0,2,5] [] [] t138858 = true := by
  decide +kernel
def t138857 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138857_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,9,0,2,5] [10] [] t138857 = true := by
  decide +kernel
def t138856 : CertTree := (.conflictDup 4 6 7 10)
theorem t138856_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,0,10,2,5] [] [] t138856 = true := by
  decide +kernel
def t138855 : CertTree := (.branch false t173533 [(2,t173534),(7,t173535)])
theorem t138855_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,10,0,2,5] [] [] t138855 = true := by
  dsimp only [t138855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173533_ok,t173534_ok,t173535_ok]
  decide +kernel
def t138854 : CertTree := (.conflictDup 1 4 4 6)
theorem t138854_ok : checkTreeNode 11 72 11 [3,1,10,6,8,9,0,0,2,5] [] [] t138854 = true := by
  decide +kernel
def t138853 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138853_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,0,0,2,5] [10] [] t138853 = true := by
  decide +kernel
def t100069 : CertTree := (.advance 7 9 t138928)
theorem t100069_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,9,8,2,5] [] [] t100069 = true := by
  dsimp only [t100069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138928_ok]
  decide +kernel
def t100068 : CertTree := (.conflictDup 4 6 7 10)
theorem t100068_ok : checkTreeNode 11 72 10 [3,1,0,0,6,9,0,8,2,5] [] [] t100068 = true := by
  decide +kernel
def t100067 : CertTree := (.conflictDup 3 5 7 10)
theorem t100067_ok : checkTreeNode 11 72 10 [3,1,0,9,6,0,0,8,2,5] [] [] t100067 = true := by
  decide +kernel
def t100066 : CertTree := (.conflictDup 1 3 7 9)
theorem t100066_ok : checkTreeNode 11 72 10 [3,1,9,0,6,0,0,8,2,5] [] [] t100066 = true := by
  decide +kernel
def t100065 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t100065_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,0,8,2,5] [9] [] t100065 = true := by
  decide +kernel
def t100064 : CertTree := (.branch false t138924 [(2,t138925),(3,t138926),(5,t138927)])
theorem t100064_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,8,9,2,5] [] [] t100064 = true := by
  dsimp only [t100064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138924_ok,t138925_ok,t138926_ok,t138927_ok]
  decide +kernel
def t100063 : CertTree := (.branch false t138920 [(2,t138921),(3,t138922),(7,t138923)])
theorem t100063_ok : checkTreeNode 11 72 10 [3,1,0,0,6,9,8,0,2,5] [] [] t100063 = true := by
  dsimp only [t100063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138920_ok,t138921_ok,t138922_ok,t138923_ok]
  decide +kernel
def t100062 : CertTree := (.branch false t138916 [(2,t138917),(5,t138918),(7,t138919)])
theorem t100062_ok : checkTreeNode 11 72 10 [3,1,0,9,6,0,8,0,2,5] [] [] t100062 = true := by
  dsimp only [t100062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138916_ok,t138917_ok,t138918_ok,t138919_ok]
  decide +kernel
def t100061 : CertTree := (.advance 1 3 t138915)
theorem t100061_ok : checkTreeNode 11 72 10 [3,1,9,0,6,0,8,0,2,5] [] [] t100061 = true := by
  dsimp only [t100061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138915_ok]
  decide +kernel
def t100060 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100060_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,8,0,2,5] [9] [] t100060 = true := by
  decide +kernel
def t100059 : CertTree := (.branch false t138911 [(2,t138912),(3,t138913),(6,t138914)])
theorem t100059_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,0,9,2,5] [] [] t100059 = true := by
  dsimp only [t100059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138911_ok,t138912_ok,t138913_ok,t138914_ok]
  decide +kernel
def t100058 : CertTree := (.branch false t138907 [(2,t138908),(3,t138909),(7,t138910)])
theorem t100058_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,9,0,2,5] [] [] t100058 = true := by
  dsimp only [t100058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138907_ok,t138908_ok,t138909_ok,t138910_ok]
  decide +kernel
def t100057 : CertTree := (.branch false t138903 [(2,t138904),(6,t138905),(7,t138906)])
theorem t100057_ok : checkTreeNode 11 72 10 [3,1,0,9,6,8,0,0,2,5] [] [] t100057 = true := by
  dsimp only [t100057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138903_ok,t138904_ok,t138905_ok,t138906_ok]
  decide +kernel
def t100056 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t100056_ok : checkTreeNode 11 72 10 [3,1,9,0,6,8,0,0,2,5] [] [] t100056 = true := by
  decide +kernel
def t100055 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100055_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,0,0,2,5] [9] [] t100055 = true := by
  decide +kernel
def t100054 : CertTree := (.branch false t138899 [(2,t138900),(5,t138901),(6,t138902)])
theorem t100054_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,0,9,2,5] [] [] t100054 = true := by
  dsimp only [t100054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138899_ok,t138900_ok,t138901_ok,t138902_ok]
  decide +kernel
def t100053 : CertTree := (.branch false t138895 [(2,t138896),(5,t138897),(7,t138898)])
theorem t100053_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,9,0,2,5] [] [] t100053 = true := by
  dsimp only [t100053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138895_ok,t138896_ok,t138897_ok,t138898_ok]
  decide +kernel
def t100052 : CertTree := (.branch false t138891 [(2,t138892),(6,t138893),(7,t138894)])
theorem t100052_ok : checkTreeNode 11 72 10 [3,1,0,8,6,9,0,0,2,5] [] [] t100052 = true := by
  dsimp only [t100052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138891_ok,t138892_ok,t138893_ok,t138894_ok]
  decide +kernel
def t100051 : CertTree := (.dual 2 [(2,p 0x89e318c)] [])
theorem t100051_ok : checkTreeNode 11 72 10 [3,1,9,8,6,0,0,0,2,5] [] [] t100051 = true := by
  decide +kernel
def t100050 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100050_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,0,0,2,5] [9] [] t100050 = true := by
  decide +kernel
def t100049 : CertTree := (.advance 7 9 t138890)
theorem t100049_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,9,8,2,5] [] [] t100049 = true := by
  dsimp only [t100049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138890_ok]
  decide +kernel
def t100048 : CertTree := (.advance 7 9 t138889)
theorem t100048_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,0,8,2,5] [] [] t100048 = true := by
  dsimp only [t100048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138889_ok]
  decide +kernel
def t100047 : CertTree := (.conflictDup 3 5 7 10)
theorem t100047_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,0,8,2,5] [] [] t100047 = true := by
  decide +kernel
def t100046 : CertTree := (.conflictDup 2 4 7 10)
theorem t100046_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,0,8,2,5] [] [] t100046 = true := by
  decide +kernel
def t100045 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t100045_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,0,8,2,5] [9] [] t100045 = true := by
  decide +kernel
def t100044 : CertTree := (.branch false t138885 [(2,t138886),(4,t138887),(5,t138888)])
theorem t100044_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,8,9,2,5] [] [] t100044 = true := by
  dsimp only [t100044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138885_ok,t138886_ok,t138887_ok,t138888_ok]
  decide +kernel
def t100043 : CertTree := (.branch false t138881 [(2,t138882),(4,t138883),(7,t138884)])
theorem t100043_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,8,0,2,5] [] [] t100043 = true := by
  dsimp only [t100043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138881_ok,t138882_ok,t138883_ok,t138884_ok]
  decide +kernel
def t100042 : CertTree := (.branch false t138877 [(2,t138878),(5,t138879),(7,t138880)])
theorem t100042_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,8,0,2,5] [] [] t100042 = true := by
  dsimp only [t100042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138877_ok,t138878_ok,t138879_ok,t138880_ok]
  decide +kernel
def t100041 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t100041_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,8,0,2,5] [] [] t100041 = true := by
  decide +kernel
def t100040 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100040_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,8,0,2,5] [9] [] t100040 = true := by
  decide +kernel
def t100039 : CertTree := (.branch false t138873 [(2,t138874),(4,t138875),(6,t138876)])
theorem t100039_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,0,9,2,5] [] [] t100039 = true := by
  dsimp only [t100039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138873_ok,t138874_ok,t138875_ok,t138876_ok]
  decide +kernel
def t100038 : CertTree := (.branch false t138869 [(2,t138870),(4,t138871),(7,t138872)])
theorem t100038_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,9,0,2,5] [] [] t100038 = true := by
  dsimp only [t100038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138869_ok,t138870_ok,t138871_ok,t138872_ok]
  decide +kernel
def t100037 : CertTree := (.branch false t138865 [(2,t138866),(6,t138867),(7,t138868)])
theorem t100037_ok : checkTreeNode 11 72 10 [3,1,0,6,9,8,0,0,2,5] [] [] t100037 = true := by
  dsimp only [t100037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138865_ok,t138866_ok,t138867_ok,t138868_ok]
  decide +kernel
def t100036 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t100036_ok : checkTreeNode 11 72 10 [3,1,9,6,0,8,0,0,2,5] [] [] t100036 = true := by
  decide +kernel
def t100035 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100035_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,0,0,2,5] [9] [] t100035 = true := by
  decide +kernel
def t100034 : CertTree := (.branch false t138861 [(2,t138862),(5,t138863),(6,t138864)])
theorem t100034_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,0,9,2,5] [] [] t100034 = true := by
  dsimp only [t100034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138861_ok,t138862_ok,t138863_ok,t138864_ok]
  decide +kernel
def t100033 : CertTree := (.branch false t138857 [(2,t138858),(5,t138859),(7,t138860)])
theorem t100033_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,9,0,2,5] [] [] t100033 = true := by
  dsimp only [t100033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138857_ok,t138858_ok,t138859_ok,t138860_ok]
  decide +kernel
def t100032 : CertTree := (.branch false t138853 [(2,t138854),(6,t138855),(7,t138856)])
theorem t100032_ok : checkTreeNode 11 72 10 [3,1,0,6,8,9,0,0,2,5] [] [] t100032 = true := by
  dsimp only [t100032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138853_ok,t138854_ok,t138855_ok,t138856_ok]
  decide +kernel
def t100031 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t100031_ok : checkTreeNode 11 72 10 [3,1,9,6,8,0,0,0,2,5] [] [] t100031 = true := by
  decide +kernel
def t100030 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100030_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,0,0,2,5] [9] [] t100030 = true := by
  decide +kernel
def t61723 : CertTree := (.branch false t100065 [(2,t100066),(3,t100067),(5,t100068),(6,t100069)])
theorem t61723_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,8,2,5] [] [] t61723 = true := by
  dsimp only [t61723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100065_ok,t100066_ok,t100067_ok,t100068_ok,t100069_ok]
  decide +kernel
def t61722 : CertTree := (.branch false t100060 [(2,t100061),(3,t100062),(5,t100063),(7,t100064)])
theorem t61722_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,8,0,2,5] [] [] t61722 = true := by
  dsimp only [t61722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100060_ok,t100061_ok,t100062_ok,t100063_ok,t100064_ok]
  decide +kernel
def t61721 : CertTree := (.branch false t100055 [(2,t100056),(3,t100057),(6,t100058),(7,t100059)])
theorem t61721_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,0,0,2,5] [] [] t61721 = true := by
  dsimp only [t61721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100055_ok,t100056_ok,t100057_ok,t100058_ok,t100059_ok]
  decide +kernel
def t61720 : CertTree := (.branch false t100050 [(2,t100051),(5,t100052),(6,t100053),(7,t100054)])
theorem t61720_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,0,0,2,5] [] [] t61720 = true := by
  dsimp only [t61720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100050_ok,t100051_ok,t100052_ok,t100053_ok,t100054_ok]
  decide +kernel
def t61719 : CertTree := (.dual 2 [(1,p 0x133c63182108),(1,p 0x3c63182108)] [])
theorem t61719_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,0,0,2,5] [] [] t61719 = true := by
  decide +kernel
def t61718 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t61718_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,0,2,5] [8] [] t61718 = true := by
  decide +kernel
def t61717 : CertTree := (.branch false t100045 [(2,t100046),(4,t100047),(5,t100048),(6,t100049)])
theorem t61717_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,8,2,5] [] [] t61717 = true := by
  dsimp only [t61717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100045_ok,t100046_ok,t100047_ok,t100048_ok,t100049_ok]
  decide +kernel
def t61716 : CertTree := (.branch false t100040 [(2,t100041),(4,t100042),(5,t100043),(7,t100044)])
theorem t61716_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,8,0,2,5] [] [] t61716 = true := by
  dsimp only [t61716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100040_ok,t100041_ok,t100042_ok,t100043_ok,t100044_ok]
  decide +kernel
def t61715 : CertTree := (.branch false t100035 [(2,t100036),(4,t100037),(6,t100038),(7,t100039)])
theorem t61715_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,0,0,2,5] [] [] t61715 = true := by
  dsimp only [t61715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100035_ok,t100036_ok,t100037_ok,t100038_ok,t100039_ok]
  decide +kernel
def t61714 : CertTree := (.branch false t100030 [(2,t100031),(5,t100032),(6,t100033),(7,t100034)])
theorem t61714_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,0,0,2,5] [] [] t61714 = true := by
  dsimp only [t61714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100030_ok,t100031_ok,t100032_ok,t100033_ok,t100034_ok]
  decide +kernel
def t61713 : CertTree := (.dual 8 [(1,p 0x1544f3452902946),(1,p 0x2289e314a),(2,p 0x2279a294a)] [])
theorem t61713_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,0,0,2,5] [] [] t61713 = true := by
  decide +kernel
def t61712 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61712_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,0,2,5] [8] [] t61712 = true := by
  decide +kernel
def t31468 : CertTree := (.branch false t61718 [(2,t61719),(3,t61720),(5,t61721),(6,t61722),(7,t61723)])
theorem t31468_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,0,0,2,5] [] [] t31468 = true := by
  dsimp only [t31468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61718_ok,t61719_ok,t61720_ok,t61721_ok,t61722_ok,t61723_ok]
  decide +kernel
def t31467 : CertTree := (.branch false t61712 [(2,t61713),(4,t61714),(5,t61715),(6,t61716),(7,t61717)])
theorem t31467_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,0,0,2,5] [] [] t31467 = true := by
  dsimp only [t31467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61712_ok,t61713_ok,t61714_ok,t61715_ok,t61716_ok,t61717_ok]
  decide +kernel
def t13217 : CertTree := (.advance 8 10 t31468)
theorem t13217_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,0,0,2,5] [] [] t13217 = true := by
  dsimp only [t13217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31468_ok]
  decide +kernel
def t13216 : CertTree := (.advance 8 10 t31467)
theorem t13216_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,0,0,2,5] [] [] t13216 = true := by
  dsimp only [t13216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31467_ok]
  decide +kernel
end Pure11L72
