import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220385 : CertTree := (.conflictDup 0 3 7 10)
theorem t220385_ok : checkTreeNode 11 72 15 [1,2,14,5,8,12,9,6,4,7] [] [] t220385 = true := by
  decide +kernel
def t220384 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220384_ok : checkTreeNode 11 72 15 [1,2,0,5,8,12,9,6,4,7] [14] [] t220384 = true := by
  decide +kernel
def t207820 : CertTree := (.conflictDup 1 3 6 8)
theorem t207820_ok : checkTreeNode 11 72 14 [1,2,13,5,9,12,8,7,4,6] [] [] t207820 = true := by
  decide +kernel
def t207819 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t207819_ok : checkTreeNode 11 72 14 [1,2,0,5,9,12,8,7,4,6] [13] [] t207819 = true := by
  decide +kernel
def t207818 : CertTree := (.branch false t220384 [(2,t220385)])
theorem t207818_ok : checkTreeNode 11 72 14 [1,2,0,5,8,12,9,6,4,7] [] [] t207818 = true := by
  dsimp only [t207818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220384_ok,t220385_ok]
  decide +kernel
def t183751 : CertTree := (.branch false t207819 [(2,t207820)])
theorem t183751_ok : checkTreeNode 11 72 13 [1,2,0,5,9,12,8,7,4,6] [] [] t183751 = true := by
  dsimp only [t183751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207819_ok,t207820_ok]
  decide +kernel
def t183750 : CertTree := (.conflictDup 2 4 7 10)
theorem t183750_ok : checkTreeNode 11 72 13 [1,2,12,5,9,0,8,7,4,6] [] [] t183750 = true := by
  decide +kernel
def t183749 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183749_ok : checkTreeNode 11 72 13 [1,2,0,5,9,0,8,7,4,6] [12] [] t183749 = true := by
  decide +kernel
def t183748 : CertTree := (.conflictDup 4 6 6 9)
theorem t183748_ok : checkTreeNode 11 72 13 [1,2,0,5,8,12,9,7,4,6] [] [] t183748 = true := by
  decide +kernel
def t183747 : CertTree := (.conflictDup 2 4 7 10)
theorem t183747_ok : checkTreeNode 11 72 13 [1,2,12,5,8,0,9,7,4,6] [] [] t183747 = true := by
  decide +kernel
def t183746 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183746_ok : checkTreeNode 11 72 13 [1,2,0,5,8,0,9,7,4,6] [12] [] t183746 = true := by
  decide +kernel
def t183745 : CertTree := (.conflictDup 1 4 7 10)
theorem t183745_ok : checkTreeNode 11 72 13 [1,2,12,5,11,7,8,9,4,6] [] [] t183745 = true := by
  decide +kernel
def t183744 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183744_ok : checkTreeNode 11 72 13 [1,2,0,5,11,7,8,9,4,6] [12] [] t183744 = true := by
  decide +kernel
def t183743 : CertTree := (.advance 3 5 t207818)
theorem t183743_ok : checkTreeNode 11 72 13 [1,2,0,5,8,12,9,6,4,7] [] [] t183743 = true := by
  dsimp only [t183743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207818_ok]
  decide +kernel
def t183742 : CertTree := (.conflictDup 2 4 7 10)
theorem t183742_ok : checkTreeNode 11 72 13 [1,2,12,5,8,0,9,6,4,7] [] [] t183742 = true := by
  decide +kernel
def t183741 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183741_ok : checkTreeNode 11 72 13 [1,2,0,5,8,0,9,6,4,7] [12] [] t183741 = true := by
  decide +kernel
def t183740 : CertTree := (.conflictDup 1 3 7 9)
theorem t183740_ok : checkTreeNode 11 72 13 [1,2,12,5,8,9,6,10,4,7] [] [] t183740 = true := by
  decide +kernel
def t183739 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183739_ok : checkTreeNode 11 72 13 [1,2,0,5,8,9,6,10,4,7] [12] [] t183739 = true := by
  decide +kernel
def t151498 : CertTree := (.branch false t183749 [(2,t183750),(5,t183751)])
theorem t151498_ok : checkTreeNode 11 72 12 [1,2,0,5,9,0,8,7,4,6] [] [] t151498 = true := by
  dsimp only [t151498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183749_ok,t183750_ok,t183751_ok]
  decide +kernel
def t151497 : CertTree := (.branch false t183746 [(2,t183747),(5,t183748)])
theorem t151497_ok : checkTreeNode 11 72 12 [1,2,0,5,8,0,9,7,4,6] [] [] t151497 = true := by
  dsimp only [t151497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183746_ok,t183747_ok,t183748_ok]
  decide +kernel
def t151496 : CertTree := (.conflictDup 3 6 6 10)
theorem t151496_ok : checkTreeNode 11 72 12 [1,2,0,5,11,9,7,8,4,6] [] [] t151496 = true := by
  decide +kernel
def t151495 : CertTree := (.conflictDup 1 4 7 10)
theorem t151495_ok : checkTreeNode 11 72 12 [1,2,11,5,0,9,7,8,4,6] [] [] t151495 = true := by
  decide +kernel
def t151494 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151494_ok : checkTreeNode 11 72 12 [1,2,0,5,0,9,7,8,4,6] [11] [] t151494 = true := by
  decide +kernel
def t151493 : CertTree := (.conflictDup 5 7 7 10)
theorem t151493_ok : checkTreeNode 11 72 12 [1,2,0,5,9,11,7,8,4,6] [] [] t151493 = true := by
  decide +kernel
def t151492 : CertTree := (.conflictDup 1 4 7 10)
theorem t151492_ok : checkTreeNode 11 72 12 [1,2,11,5,9,0,7,8,4,6] [] [] t151492 = true := by
  decide +kernel
def t151491 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151491_ok : checkTreeNode 11 72 12 [1,2,0,5,9,0,7,8,4,6] [11] [] t151491 = true := by
  decide +kernel
def t151490 : CertTree := (.conflictDup 4 6 7 10)
theorem t151490_ok : checkTreeNode 11 72 12 [1,2,0,5,11,8,7,9,4,6] [] [] t151490 = true := by
  decide +kernel
def t151489 : CertTree := (.conflictDup 0 4 7 10)
theorem t151489_ok : checkTreeNode 11 72 12 [1,2,11,5,0,8,7,9,4,6] [] [] t151489 = true := by
  decide +kernel
def t151488 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151488_ok : checkTreeNode 11 72 12 [1,2,0,5,0,8,7,9,4,6] [11] [] t151488 = true := by
  decide +kernel
def t151487 : CertTree := (.conflictDup 5 7 7 9)
theorem t151487_ok : checkTreeNode 11 72 12 [1,2,0,5,9,8,7,11,4,6] [] [] t151487 = true := by
  decide +kernel
def t151486 : CertTree := (.conflictDup 0 3 3 5)
theorem t151486_ok : checkTreeNode 11 72 12 [1,2,11,5,9,8,7,0,4,6] [] [] t151486 = true := by
  decide +kernel
def t151485 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t151485_ok : checkTreeNode 11 72 12 [1,2,0,5,9,8,7,0,4,6] [11] [] t151485 = true := by
  decide +kernel
def t151484 : CertTree := (.conflictDup 3 6 6 9)
theorem t151484_ok : checkTreeNode 11 72 12 [1,2,0,5,8,9,7,11,4,6] [] [] t151484 = true := by
  decide +kernel
def t151483 : CertTree := (.conflictDup 2 4 5 7)
theorem t151483_ok : checkTreeNode 11 72 12 [1,2,11,5,8,9,7,0,4,6] [] [] t151483 = true := by
  decide +kernel
def t151482 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t151482_ok : checkTreeNode 11 72 12 [1,2,0,5,8,9,7,0,4,6] [11] [] t151482 = true := by
  decide +kernel
def t151481 : CertTree := (.conflictDup 4 6 7 10)
theorem t151481_ok : checkTreeNode 11 72 12 [1,2,0,5,11,7,9,8,4,6] [] [] t151481 = true := by
  decide +kernel
def t151480 : CertTree := (.conflictDup 1 4 7 10)
theorem t151480_ok : checkTreeNode 11 72 12 [1,2,11,5,0,7,9,8,4,6] [] [] t151480 = true := by
  decide +kernel
def t151479 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151479_ok : checkTreeNode 11 72 12 [1,2,0,5,0,7,9,8,4,6] [11] [] t151479 = true := by
  decide +kernel
def t151478 : CertTree := (.conflictDup 5 7 7 10)
theorem t151478_ok : checkTreeNode 11 72 12 [1,2,0,5,9,7,11,8,4,6] [] [] t151478 = true := by
  decide +kernel
def t151477 : CertTree := (.conflictDup 1 4 7 10)
theorem t151477_ok : checkTreeNode 11 72 12 [1,2,11,5,9,7,0,8,4,6] [] [] t151477 = true := by
  decide +kernel
def t151476 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t151476_ok : checkTreeNode 11 72 12 [1,2,0,5,9,7,0,8,4,6] [11] [] t151476 = true := by
  decide +kernel
def t151475 : CertTree := (.branch false t183744 [(2,t183745)])
theorem t151475_ok : checkTreeNode 11 72 12 [1,2,0,5,11,7,8,9,4,6] [] [] t151475 = true := by
  dsimp only [t151475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183744_ok,t183745_ok]
  decide +kernel
def t151474 : CertTree := (.conflictDup 0 4 7 10)
theorem t151474_ok : checkTreeNode 11 72 12 [1,2,11,5,0,7,8,9,4,6] [] [] t151474 = true := by
  decide +kernel
def t151473 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151473_ok : checkTreeNode 11 72 12 [1,2,0,5,0,7,8,9,4,6] [11] [] t151473 = true := by
  decide +kernel
def t151472 : CertTree := (.conflictDup 3 6 7 10)
theorem t151472_ok : checkTreeNode 11 72 12 [1,2,0,5,9,7,8,11,4,6] [] [] t151472 = true := by
  decide +kernel
def t151471 : CertTree := (.conflictDup 2 4 4 6)
theorem t151471_ok : checkTreeNode 11 72 12 [1,2,11,5,9,7,8,0,4,6] [] [] t151471 = true := by
  decide +kernel
def t151470 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t151470_ok : checkTreeNode 11 72 12 [1,2,0,5,9,7,8,0,4,6] [11] [] t151470 = true := by
  decide +kernel
def t151469 : CertTree := (.conflictDup 4 6 7 9)
theorem t151469_ok : checkTreeNode 11 72 12 [1,2,0,5,8,7,9,11,4,6] [] [] t151469 = true := by
  decide +kernel
def t151468 : CertTree := (.conflictDup 2 4 5 7)
theorem t151468_ok : checkTreeNode 11 72 12 [1,2,11,5,8,7,9,0,4,6] [] [] t151468 = true := by
  decide +kernel
def t151467 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t151467_ok : checkTreeNode 11 72 12 [1,2,0,5,8,7,9,0,4,6] [11] [] t151467 = true := by
  decide +kernel
def t151466 : CertTree := (.conflictDup 5 7 7 10)
theorem t151466_ok : checkTreeNode 11 72 12 [1,2,0,5,7,11,8,9,4,6] [] [] t151466 = true := by
  decide +kernel
def t151465 : CertTree := (.conflictDup 0 4 7 10)
theorem t151465_ok : checkTreeNode 11 72 12 [1,2,11,5,7,0,8,9,4,6] [] [] t151465 = true := by
  decide +kernel
def t151464 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151464_ok : checkTreeNode 11 72 12 [1,2,0,5,7,0,8,9,4,6] [11] [] t151464 = true := by
  decide +kernel
def t151463 : CertTree := (.conflictDup 3 6 7 10)
theorem t151463_ok : checkTreeNode 11 72 12 [1,2,0,5,7,9,8,11,4,6] [] [] t151463 = true := by
  decide +kernel
def t151462 : CertTree := (.conflictDup 2 4 4 6)
theorem t151462_ok : checkTreeNode 11 72 12 [1,2,11,5,7,9,8,0,4,6] [] [] t151462 = true := by
  decide +kernel
def t151461 : CertTree := (.dual 8 [(1,p 0x2a520e2c518820c2),(2,p 0x4210)] [])
theorem t151461_ok : checkTreeNode 11 72 12 [1,2,0,5,7,9,8,0,4,6] [11] [] t151461 = true := by
  decide +kernel
def t151460 : CertTree := (.conflictDup 5 7 7 10)
theorem t151460_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,11,9,4,6] [] [] t151460 = true := by
  decide +kernel
def t151459 : CertTree := (.conflictDup 0 4 7 10)
theorem t151459_ok : checkTreeNode 11 72 12 [1,2,11,5,7,8,0,9,4,6] [] [] t151459 = true := by
  decide +kernel
def t151458 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t151458_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,0,9,4,6] [11] [] t151458 = true := by
  decide +kernel
def t151457 : CertTree := (.conflictDup 4 6 7 9)
theorem t151457_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,9,11,4,6] [] [] t151457 = true := by
  decide +kernel
def t151456 : CertTree := (.dual 10000 [(909,p 0x2a420e),(6364,p 0x4210)] [])
theorem t151456_ok : checkTreeNode 11 72 12 [1,2,11,5,7,8,9,0,4,6] [] [] t151456 = true := by
  decide +kernel
def t151455 : CertTree := (.dual 8 [(1,p 0x2a520e2c518820c2),(2,p 0x4210)] [])
theorem t151455_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,9,0,4,6] [11] [] t151455 = true := by
  decide +kernel
def t151454 : CertTree := (.branch false t183741 [(2,t183742),(5,t183743)])
theorem t151454_ok : checkTreeNode 11 72 12 [1,2,0,5,8,0,9,6,4,7] [] [] t151454 = true := by
  dsimp only [t151454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183741_ok,t183742_ok,t183743_ok]
  decide +kernel
def t151453 : CertTree := (.conflictDup 3 6 6 10)
theorem t151453_ok : checkTreeNode 11 72 12 [1,2,0,5,11,9,7,6,4,8] [] [] t151453 = true := by
  decide +kernel
def t151452 : CertTree := (.conflictDup 1 4 7 10)
theorem t151452_ok : checkTreeNode 11 72 12 [1,2,11,5,0,9,7,6,4,8] [] [] t151452 = true := by
  decide +kernel
def t151451 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151451_ok : checkTreeNode 11 72 12 [1,2,0,5,0,9,7,6,4,8] [11] [] t151451 = true := by
  decide +kernel
def t151450 : CertTree := (.conflictDup 5 7 7 10)
theorem t151450_ok : checkTreeNode 11 72 12 [1,2,0,5,9,11,7,6,4,8] [] [] t151450 = true := by
  decide +kernel
def t151449 : CertTree := (.conflictDup 1 4 7 10)
theorem t151449_ok : checkTreeNode 11 72 12 [1,2,11,5,9,0,7,6,4,8] [] [] t151449 = true := by
  decide +kernel
def t151448 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151448_ok : checkTreeNode 11 72 12 [1,2,0,5,9,0,7,6,4,8] [11] [] t151448 = true := by
  decide +kernel
def t151447 : CertTree := (.conflictDup 4 6 7 10)
theorem t151447_ok : checkTreeNode 11 72 12 [1,2,0,5,11,7,9,6,4,8] [] [] t151447 = true := by
  decide +kernel
def t151446 : CertTree := (.conflictDup 1 4 7 10)
theorem t151446_ok : checkTreeNode 11 72 12 [1,2,11,5,0,7,9,6,4,8] [] [] t151446 = true := by
  decide +kernel
def t151445 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151445_ok : checkTreeNode 11 72 12 [1,2,0,5,0,7,9,6,4,8] [11] [] t151445 = true := by
  decide +kernel
def t151444 : CertTree := (.conflictDup 5 7 7 10)
theorem t151444_ok : checkTreeNode 11 72 12 [1,2,0,5,9,7,11,6,4,8] [] [] t151444 = true := by
  decide +kernel
def t151443 : CertTree := (.conflictDup 1 4 7 10)
theorem t151443_ok : checkTreeNode 11 72 12 [1,2,11,5,9,7,0,6,4,8] [] [] t151443 = true := by
  decide +kernel
def t151442 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151442_ok : checkTreeNode 11 72 12 [1,2,0,5,9,7,0,6,4,8] [11] [] t151442 = true := by
  decide +kernel
def t151441 : CertTree := (.conflictDup 5 7 7 10)
theorem t151441_ok : checkTreeNode 11 72 12 [1,2,0,5,7,11,8,6,4,9] [] [] t151441 = true := by
  decide +kernel
def t151440 : CertTree := (.conflictDup 1 3 8 10)
theorem t151440_ok : checkTreeNode 11 72 12 [1,2,11,5,7,0,8,6,4,9] [] [] t151440 = true := by
  decide +kernel
def t151439 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151439_ok : checkTreeNode 11 72 12 [1,2,0,5,7,0,8,6,4,9] [11] [] t151439 = true := by
  decide +kernel
def t151438 : CertTree := (.conflictDup 5 7 7 10)
theorem t151438_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,11,6,4,9] [] [] t151438 = true := by
  decide +kernel
def t151437 : CertTree := (.conflictDup 1 3 8 10)
theorem t151437_ok : checkTreeNode 11 72 12 [1,2,11,5,7,8,0,6,4,9] [] [] t151437 = true := by
  decide +kernel
def t151436 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151436_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,0,6,4,9] [11] [] t151436 = true := by
  decide +kernel
def t151435 : CertTree := (.branch false t183739 [(2,t183740)])
theorem t151435_ok : checkTreeNode 11 72 12 [1,2,0,5,8,9,6,10,4,7] [] [] t151435 = true := by
  dsimp only [t151435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183739_ok,t183740_ok]
  decide +kernel
def t113182 : CertTree := (.advance 7 9 t151498)
theorem t113182_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,8,7,4,6] [] [] t113182 = true := by
  dsimp only [t113182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151498_ok]
  decide +kernel
def t113181 : CertTree := (.advance 7 9 t151497)
theorem t113181_ok : checkTreeNode 11 72 11 [1,2,0,5,8,0,9,7,4,6] [] [] t113181 = true := by
  dsimp only [t113181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151497_ok]
  decide +kernel
def t113180 : CertTree := (.branch false t151494 [(2,t151495),(4,t151496)])
theorem t113180_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,7,8,4,6] [] [] t113180 = true := by
  dsimp only [t113180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151494_ok,t151495_ok,t151496_ok]
  decide +kernel
def t113179 : CertTree := (.branch false t151491 [(2,t151492),(5,t151493)])
theorem t113179_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,7,8,4,6] [] [] t113179 = true := by
  dsimp only [t113179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151491_ok,t151492_ok,t151493_ok]
  decide +kernel
def t113178 : CertTree := (.branch false t151488 [(2,t151489),(4,t151490)])
theorem t113178_ok : checkTreeNode 11 72 11 [1,2,0,5,0,8,7,9,4,6] [] [] t113178 = true := by
  dsimp only [t113178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151488_ok,t151489_ok,t151490_ok]
  decide +kernel
def t113177 : CertTree := (.branch false t151485 [(2,t151486),(7,t151487)])
theorem t113177_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,7,0,4,6] [] [] t113177 = true := by
  dsimp only [t113177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151485_ok,t151486_ok,t151487_ok]
  decide +kernel
def t113176 : CertTree := (.branch false t151482 [(2,t151483),(7,t151484)])
theorem t113176_ok : checkTreeNode 11 72 11 [1,2,0,5,8,9,7,0,4,6] [] [] t113176 = true := by
  dsimp only [t113176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151482_ok,t151483_ok,t151484_ok]
  decide +kernel
def t113175 : CertTree := (.branch false t151479 [(2,t151480),(4,t151481)])
theorem t113175_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,9,8,4,6] [] [] t113175 = true := by
  dsimp only [t113175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151479_ok,t151480_ok,t151481_ok]
  decide +kernel
def t113174 : CertTree := (.branch false t151476 [(2,t151477),(6,t151478)])
theorem t113174_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,0,8,4,6] [] [] t113174 = true := by
  dsimp only [t113174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151476_ok,t151477_ok,t151478_ok]
  decide +kernel
def t113173 : CertTree := (.branch false t151473 [(2,t151474),(4,t151475)])
theorem t113173_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,8,9,4,6] [] [] t113173 = true := by
  dsimp only [t113173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151473_ok,t151474_ok,t151475_ok]
  decide +kernel
def t113172 : CertTree := (.branch false t151470 [(2,t151471),(7,t151472)])
theorem t113172_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,8,0,4,6] [] [] t113172 = true := by
  dsimp only [t113172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151470_ok,t151471_ok,t151472_ok]
  decide +kernel
def t113171 : CertTree := (.branch false t151467 [(2,t151468),(7,t151469)])
theorem t113171_ok : checkTreeNode 11 72 11 [1,2,0,5,8,7,9,0,4,6] [] [] t113171 = true := by
  dsimp only [t113171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151467_ok,t151468_ok,t151469_ok]
  decide +kernel
def t113170 : CertTree := (.branch false t151464 [(2,t151465),(5,t151466)])
theorem t113170_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,8,9,4,6] [] [] t113170 = true := by
  dsimp only [t113170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151464_ok,t151465_ok,t151466_ok]
  decide +kernel
def t113169 : CertTree := (.branch false t151461 [(2,t151462),(7,t151463)])
theorem t113169_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,8,0,4,6] [] [] t113169 = true := by
  dsimp only [t113169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151461_ok,t151462_ok,t151463_ok]
  decide +kernel
def t113168 : CertTree := (.branch false t151458 [(2,t151459),(6,t151460)])
theorem t113168_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,0,9,4,6] [] [] t113168 = true := by
  dsimp only [t113168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151458_ok,t151459_ok,t151460_ok]
  decide +kernel
def t113167 : CertTree := (.branch false t151455 [(2,t151456),(7,t151457)])
theorem t113167_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,9,0,4,6] [] [] t113167 = true := by
  dsimp only [t113167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151455_ok,t151456_ok,t151457_ok]
  decide +kernel
def t113166 : CertTree := (.advance 8 10 t151454)
theorem t113166_ok : checkTreeNode 11 72 11 [1,2,0,5,8,0,9,6,4,7] [] [] t113166 = true := by
  dsimp only [t113166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151454_ok]
  decide +kernel
def t113165 : CertTree := (.branch false t151451 [(2,t151452),(4,t151453)])
theorem t113165_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,7,6,4,8] [] [] t113165 = true := by
  dsimp only [t113165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151451_ok,t151452_ok,t151453_ok]
  decide +kernel
def t113164 : CertTree := (.branch false t151448 [(2,t151449),(5,t151450)])
theorem t113164_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,7,6,4,8] [] [] t113164 = true := by
  dsimp only [t113164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151448_ok,t151449_ok,t151450_ok]
  decide +kernel
def t113163 : CertTree := (.branch false t151445 [(2,t151446),(4,t151447)])
theorem t113163_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,9,6,4,8] [] [] t113163 = true := by
  dsimp only [t113163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151445_ok,t151446_ok,t151447_ok]
  decide +kernel
def t113162 : CertTree := (.branch false t151442 [(2,t151443),(6,t151444)])
theorem t113162_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,0,6,4,8] [] [] t113162 = true := by
  dsimp only [t113162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151442_ok,t151443_ok,t151444_ok]
  decide +kernel
def t113161 : CertTree := (.branch false t151439 [(2,t151440),(5,t151441)])
theorem t113161_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,8,6,4,9] [] [] t113161 = true := by
  dsimp only [t113161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151439_ok,t151440_ok,t151441_ok]
  decide +kernel
def t113160 : CertTree := (.branch false t151436 [(2,t151437),(6,t151438)])
theorem t113160_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,0,6,4,9] [] [] t113160 = true := by
  dsimp only [t113160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151436_ok,t151437_ok,t151438_ok]
  decide +kernel
def t113159 : CertTree := (.conflictDup 4 6 7 10)
theorem t113159_ok : checkTreeNode 11 72 11 [1,2,0,5,10,9,6,8,4,7] [] [] t113159 = true := by
  decide +kernel
def t113158 : CertTree := (.conflictDup 1 3 7 9)
theorem t113158_ok : checkTreeNode 11 72 11 [1,2,10,5,0,9,6,8,4,7] [] [] t113158 = true := by
  decide +kernel
def t113157 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113157_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,6,8,4,7] [10] [] t113157 = true := by
  decide +kernel
def t113156 : CertTree := (.conflictDup 3 5 6 8)
theorem t113156_ok : checkTreeNode 11 72 11 [1,2,0,5,10,8,6,9,4,7] [] [] t113156 = true := by
  decide +kernel
def t113155 : CertTree := (.conflictDup 0 3 7 9)
theorem t113155_ok : checkTreeNode 11 72 11 [1,2,10,5,0,8,6,9,4,7] [] [] t113155 = true := by
  decide +kernel
def t113154 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113154_ok : checkTreeNode 11 72 11 [1,2,0,5,0,8,6,9,4,7] [10] [] t113154 = true := by
  decide +kernel
def t113153 : CertTree := (.advance 8 10 t151435)
theorem t113153_ok : checkTreeNode 11 72 11 [1,2,0,5,8,9,6,10,4,7] [] [] t113153 = true := by
  dsimp only [t113153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151435_ok]
  decide +kernel
def t113152 : CertTree := (.conflictDup 2 4 5 7)
theorem t113152_ok : checkTreeNode 11 72 11 [1,2,10,5,8,9,6,0,4,7] [] [] t113152 = true := by
  decide +kernel
def t113151 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113151_ok : checkTreeNode 11 72 11 [1,2,0,5,8,9,6,0,4,7] [10] [] t113151 = true := by
  decide +kernel
def t113150 : CertTree := (.conflictDup 4 6 7 10)
theorem t113150_ok : checkTreeNode 11 72 11 [1,2,0,5,10,9,6,7,4,8] [] [] t113150 = true := by
  decide +kernel
def t113149 : CertTree := (.conflictDup 1 3 8 10)
theorem t113149_ok : checkTreeNode 11 72 11 [1,2,10,5,0,9,6,7,4,8] [] [] t113149 = true := by
  decide +kernel
def t113148 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113148_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,6,7,4,8] [10] [] t113148 = true := by
  decide +kernel
def t113147 : CertTree := (.conflictDup 4 6 7 10)
theorem t113147_ok : checkTreeNode 11 72 11 [1,2,0,5,9,10,6,7,4,8] [] [] t113147 = true := by
  decide +kernel
def t113146 : CertTree := (.conflictDup 1 3 8 10)
theorem t113146_ok : checkTreeNode 11 72 11 [1,2,10,5,9,0,6,7,4,8] [] [] t113146 = true := by
  decide +kernel
def t113145 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113145_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,6,7,4,8] [10] [] t113145 = true := by
  decide +kernel
def t113144 : CertTree := (.conflictDup 4 7 7 10)
theorem t113144_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,6,10,4,8] [] [] t113144 = true := by
  decide +kernel
def t113143 : CertTree := (.conflictDup 1 3 8 10)
theorem t113143_ok : checkTreeNode 11 72 11 [1,2,10,5,9,7,6,0,4,8] [] [] t113143 = true := by
  decide +kernel
def t113142 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113142_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,6,0,4,8] [10] [] t113142 = true := by
  decide +kernel
def t113141 : CertTree := (.conflictDup 5 7 7 9)
theorem t113141_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,6,10,4,9] [] [] t113141 = true := by
  decide +kernel
def t113140 : CertTree := (.conflictDup 0 3 8 10)
theorem t113140_ok : checkTreeNode 11 72 11 [1,2,10,5,7,8,6,0,4,9] [] [] t113140 = true := by
  decide +kernel
def t113139 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113139_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,6,0,4,9] [10] [] t113139 = true := by
  decide +kernel
def t74186 : CertTree := (.conflictDup 5 7 7 10)
theorem t74186_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,8,7,4,6] [] [] t74186 = true := by
  decide +kernel
def t74185 : CertTree := (.advance 8 10 t113182)
theorem t74185_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,8,7,4,6] [] [] t74185 = true := by
  dsimp only [t74185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113182_ok]
  decide +kernel
def t74184 : CertTree := (.conflictDup 0 4 7 10)
theorem t74184_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,8,7,4,6] [] [] t74184 = true := by
  decide +kernel
def t74183 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74183_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,8,7,4,6] [9] [] t74183 = true := by
  decide +kernel
def t74182 : CertTree := (.conflictDup 5 7 7 10)
theorem t74182_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,9,7,4,6] [] [] t74182 = true := by
  decide +kernel
def t74181 : CertTree := (.conflictDup 4 6 7 10)
theorem t74181_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,0,7,4,6] [] [] t74181 = true := by
  decide +kernel
def t74180 : CertTree := (.conflictDup 0 4 7 10)
theorem t74180_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,0,7,4,6] [] [] t74180 = true := by
  decide +kernel
def t74179 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74179_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,0,7,4,6] [9] [] t74179 = true := by
  decide +kernel
def t74178 : CertTree := (.advance 8 10 t113181)
theorem t74178_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,9,7,4,6] [] [] t74178 = true := by
  dsimp only [t74178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113181_ok]
  decide +kernel
def t74177 : CertTree := (.conflictDup 4 6 7 10)
theorem t74177_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,0,7,4,6] [] [] t74177 = true := by
  decide +kernel
def t74176 : CertTree := (.conflictDup 0 4 7 10)
theorem t74176_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,0,7,4,6] [] [] t74176 = true := by
  decide +kernel
def t74175 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t74175_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,0,7,4,6] [9] [] t74175 = true := by
  decide +kernel
def t74174 : CertTree := (.advance 8 10 t113180)
theorem t74174_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,7,8,4,6] [] [] t74174 = true := by
  dsimp only [t74174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113180_ok]
  decide +kernel
def t74173 : CertTree := (.advance 8 10 t113179)
theorem t74173_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,7,8,4,6] [] [] t74173 = true := by
  dsimp only [t74173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113179_ok]
  decide +kernel
def t74172 : CertTree := (.conflictDup 0 3 7 9)
theorem t74172_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,7,8,4,6] [] [] t74172 = true := by
  decide +kernel
def t74171 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74171_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,7,8,4,6] [9] [] t74171 = true := by
  decide +kernel
def t74170 : CertTree := (.advance 8 10 t113178)
theorem t74170_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,7,9,4,6] [] [] t74170 = true := by
  dsimp only [t74170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113178_ok]
  decide +kernel
def t74169 : CertTree := (.advance 8 10 t113177)
theorem t74169_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,7,0,4,6] [] [] t74169 = true := by
  dsimp only [t74169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113177_ok]
  decide +kernel
def t74168 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t74168_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,7,0,4,6] [] [] t74168 = true := by
  decide +kernel
def t74167 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t74167_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,7,0,4,6] [9] [] t74167 = true := by
  decide +kernel
def t74166 : CertTree := (.conflictDup 3 5 7 9)
theorem t74166_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,7,9,4,6] [] [] t74166 = true := by
  decide +kernel
def t74165 : CertTree := (.advance 8 10 t113176)
theorem t74165_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,7,0,4,6] [] [] t74165 = true := by
  dsimp only [t74165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113176_ok]
  decide +kernel
def t74164 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t74164_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,7,0,4,6] [] [] t74164 = true := by
  decide +kernel
def t74163 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t74163_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,7,0,4,6] [9] [] t74163 = true := by
  decide +kernel
def t74162 : CertTree := (.advance 8 10 t113175)
theorem t74162_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,9,8,4,6] [] [] t74162 = true := by
  dsimp only [t74162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113175_ok]
  decide +kernel
def t74161 : CertTree := (.advance 8 10 t113174)
theorem t74161_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,0,8,4,6] [] [] t74161 = true := by
  dsimp only [t74161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113174_ok]
  decide +kernel
def t74160 : CertTree := (.conflictDup 0 3 7 9)
theorem t74160_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,0,8,4,6] [] [] t74160 = true := by
  decide +kernel
def t74159 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74159_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,0,8,4,6] [9] [] t74159 = true := by
  decide +kernel
def t74158 : CertTree := (.advance 8 10 t113173)
theorem t74158_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,8,9,4,6] [] [] t74158 = true := by
  dsimp only [t74158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113173_ok]
  decide +kernel
def t74157 : CertTree := (.advance 8 10 t113172)
theorem t74157_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,8,0,4,6] [] [] t74157 = true := by
  dsimp only [t74157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113172_ok]
  decide +kernel
def t74156 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t74156_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,8,0,4,6] [] [] t74156 = true := by
  decide +kernel
def t74155 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t74155_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,8,0,4,6] [9] [] t74155 = true := by
  decide +kernel
def t74154 : CertTree := (.conflictDup 3 5 7 9)
theorem t74154_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,9,4,6] [] [] t74154 = true := by
  decide +kernel
def t74153 : CertTree := (.advance 8 10 t113171)
theorem t74153_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,9,0,4,6] [] [] t74153 = true := by
  dsimp only [t74153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113171_ok]
  decide +kernel
def t74152 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t74152_ok : checkTreeNode 11 72 10 [1,2,9,5,8,7,0,0,4,6] [] [] t74152 = true := by
  decide +kernel
def t74151 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t74151_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,0,4,6] [9] [] t74151 = true := by
  decide +kernel
def t74150 : CertTree := (.advance 8 10 t113170)
theorem t74150_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,8,9,4,6] [] [] t74150 = true := by
  dsimp only [t74150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113170_ok]
  decide +kernel
def t74149 : CertTree := (.advance 8 10 t113169)
theorem t74149_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,8,0,4,6] [] [] t74149 = true := by
  dsimp only [t74149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113169_ok]
  decide +kernel
def t74148 : CertTree := (.conflictDup 0 3 3 5)
theorem t74148_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,8,0,4,6] [] [] t74148 = true := by
  decide +kernel
def t74147 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t74147_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,8,0,4,6] [9] [] t74147 = true := by
  decide +kernel
def t74146 : CertTree := (.advance 8 10 t113168)
theorem t74146_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,9,4,6] [] [] t74146 = true := by
  dsimp only [t74146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113168_ok]
  decide +kernel
def t74145 : CertTree := (.advance 8 10 t113167)
theorem t74145_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,9,0,4,6] [] [] t74145 = true := by
  dsimp only [t74145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113167_ok]
  decide +kernel
def t74144 : CertTree := (.conflictDup 0 3 3 5)
theorem t74144_ok : checkTreeNode 11 72 10 [1,2,9,5,7,8,0,0,4,6] [] [] t74144 = true := by
  decide +kernel
def t74143 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t74143_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,0,4,6] [9] [] t74143 = true := by
  decide +kernel
def t74142 : CertTree := (.conflictDup 5 7 7 10)
theorem t74142_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,8,6,4,7] [] [] t74142 = true := by
  decide +kernel
def t74141 : CertTree := (.conflictDup 3 5 6 8)
theorem t74141_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,8,6,4,7] [] [] t74141 = true := by
  decide +kernel
def t74140 : CertTree := (.conflictDup 1 3 8 10)
theorem t74140_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,8,6,4,7] [] [] t74140 = true := by
  decide +kernel
def t74139 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74139_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,8,6,4,7] [9] [] t74139 = true := by
  decide +kernel
def t74138 : CertTree := (.conflictDup 5 7 7 10)
theorem t74138_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,9,6,4,7] [] [] t74138 = true := by
  decide +kernel
def t74137 : CertTree := (.conflictDup 4 6 7 10)
theorem t74137_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,0,6,4,7] [] [] t74137 = true := by
  decide +kernel
def t74136 : CertTree := (.conflictDup 1 3 8 10)
theorem t74136_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,0,6,4,7] [] [] t74136 = true := by
  decide +kernel
def t74135 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74135_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,0,6,4,7] [9] [] t74135 = true := by
  decide +kernel
def t74134 : CertTree := (.advance 7 9 t113166)
theorem t74134_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,9,6,4,7] [] [] t74134 = true := by
  dsimp only [t74134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113166_ok]
  decide +kernel
def t74133 : CertTree := (.conflictDup 4 6 7 10)
theorem t74133_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,0,6,4,7] [] [] t74133 = true := by
  decide +kernel
def t74132 : CertTree := (.conflictDup 1 3 8 10)
theorem t74132_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,0,6,4,7] [] [] t74132 = true := by
  decide +kernel
def t74131 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t74131_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,0,6,4,7] [9] [] t74131 = true := by
  decide +kernel
def t74130 : CertTree := (.advance 7 9 t113165)
theorem t74130_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,7,6,4,8] [] [] t74130 = true := by
  dsimp only [t74130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113165_ok]
  decide +kernel
def t74129 : CertTree := (.advance 7 9 t113164)
theorem t74129_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,7,6,4,8] [] [] t74129 = true := by
  dsimp only [t74129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113164_ok]
  decide +kernel
def t74128 : CertTree := (.conflictDup 0 3 8 10)
theorem t74128_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,7,6,4,8] [] [] t74128 = true := by
  decide +kernel
def t74127 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74127_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,7,6,4,8] [9] [] t74127 = true := by
  decide +kernel
def t74126 : CertTree := (.advance 7 9 t113163)
theorem t74126_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,9,6,4,8] [] [] t74126 = true := by
  dsimp only [t74126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113163_ok]
  decide +kernel
def t74125 : CertTree := (.advance 7 9 t113162)
theorem t74125_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,0,6,4,8] [] [] t74125 = true := by
  dsimp only [t74125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113162_ok]
  decide +kernel
def t74124 : CertTree := (.conflictDup 0 3 8 10)
theorem t74124_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,0,6,4,8] [] [] t74124 = true := by
  decide +kernel
def t74123 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74123_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,0,6,4,8] [9] [] t74123 = true := by
  decide +kernel
def t74122 : CertTree := (.conflictDup 3 5 8 10)
theorem t74122_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,6,4,9] [] [] t74122 = true := by
  decide +kernel
def t74121 : CertTree := (.conflictDup 4 6 6 8)
theorem t74121_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,9,6,4,0] [] [] t74121 = true := by
  decide +kernel
def t74120 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74120_ok : checkTreeNode 11 72 10 [1,2,9,5,8,7,0,6,4,0] [] [] t74120 = true := by
  decide +kernel
def t74119 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74119_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,6,4,0] [9] [] t74119 = true := by
  decide +kernel
def t74118 : CertTree := (.advance 7 9 t113161)
theorem t74118_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,8,6,4,9] [] [] t74118 = true := by
  dsimp only [t74118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113161_ok]
  decide +kernel
def t74117 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e2c518820c2),(666,p 0xa94a48a520528e2c418820c2),(4667,p 0x5294)] [])
theorem t74117_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,8,6,4,0] [] [] t74117 = true := by
  decide +kernel
def t74116 : CertTree := (.conflictDup 2 4 6 8)
theorem t74116_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,8,6,4,0] [] [] t74116 = true := by
  decide +kernel
def t74115 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t74115_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,8,6,4,0] [9] [] t74115 = true := by
  decide +kernel
def t74114 : CertTree := (.advance 7 9 t113160)
theorem t74114_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,6,4,9] [] [] t74114 = true := by
  dsimp only [t74114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113160_ok]
  decide +kernel
def t74113 : CertTree := (.conflictDup 4 6 6 8)
theorem t74113_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,9,6,4,0] [] [] t74113 = true := by
  decide +kernel
def t74112 : CertTree := (.conflictDup 0 3 3 5)
theorem t74112_ok : checkTreeNode 11 72 10 [1,2,9,5,7,8,0,6,4,0] [] [] t74112 = true := by
  decide +kernel
def t74111 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74111_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,6,4,0] [9] [] t74111 = true := by
  decide +kernel
def t74110 : CertTree := (.branch false t113157 [(2,t113158),(4,t113159)])
theorem t74110_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,6,8,4,7] [] [] t74110 = true := by
  dsimp only [t74110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113157_ok,t113158_ok,t113159_ok]
  decide +kernel
def t74109 : CertTree := (.conflictDup 3 5 6 8)
theorem t74109_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,6,8,4,7] [] [] t74109 = true := by
  decide +kernel
def t74108 : CertTree := (.conflictDup 1 3 8 10)
theorem t74108_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,6,8,4,7] [] [] t74108 = true := by
  decide +kernel
def t74107 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74107_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,6,8,4,7] [9] [] t74107 = true := by
  decide +kernel
def t74106 : CertTree := (.branch false t113154 [(2,t113155),(4,t113156)])
theorem t74106_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,6,9,4,7] [] [] t74106 = true := by
  dsimp only [t74106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113154_ok,t113155_ok,t113156_ok]
  decide +kernel
def t74105 : CertTree := (.conflictDup 3 5 5 7)
theorem t74105_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,6,0,4,7] [] [] t74105 = true := by
  decide +kernel
def t74104 : CertTree := (.conflictDup 1 3 8 10)
theorem t74104_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,6,0,4,7] [] [] t74104 = true := by
  decide +kernel
def t74103 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t74103_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,6,0,4,7] [9] [] t74103 = true := by
  decide +kernel
def t74102 : CertTree := (.conflictDup 3 5 7 9)
theorem t74102_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,6,9,4,7] [] [] t74102 = true := by
  decide +kernel
def t74101 : CertTree := (.branch false t113151 [(2,t113152),(7,t113153)])
theorem t74101_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,6,0,4,7] [] [] t74101 = true := by
  dsimp only [t74101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113151_ok,t113152_ok,t113153_ok]
  decide +kernel
def t74100 : CertTree := (.conflictDup 1 3 8 10)
theorem t74100_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,6,0,4,7] [] [] t74100 = true := by
  decide +kernel
def t74099 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t74099_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,6,0,4,7] [9] [] t74099 = true := by
  decide +kernel
def t74098 : CertTree := (.branch false t113148 [(2,t113149),(4,t113150)])
theorem t74098_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,6,7,4,8] [] [] t74098 = true := by
  dsimp only [t74098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113148_ok,t113149_ok,t113150_ok]
  decide +kernel
def t74097 : CertTree := (.branch false t113145 [(2,t113146),(5,t113147)])
theorem t74097_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,6,7,4,8] [] [] t74097 = true := by
  dsimp only [t74097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113145_ok,t113146_ok,t113147_ok]
  decide +kernel
def t74096 : CertTree := (.conflictDup 0 3 8 10)
theorem t74096_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,6,7,4,8] [] [] t74096 = true := by
  decide +kernel
def t74095 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74095_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,6,7,4,8] [9] [] t74095 = true := by
  decide +kernel
def t74094 : CertTree := (.conflictDup 5 7 7 9)
theorem t74094_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,6,9,4,8] [] [] t74094 = true := by
  decide +kernel
def t74093 : CertTree := (.branch false t113142 [(2,t113143),(7,t113144)])
theorem t74093_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,6,0,4,8] [] [] t74093 = true := by
  dsimp only [t74093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113142_ok,t113143_ok,t113144_ok]
  decide +kernel
def t74092 : CertTree := (.conflictDup 0 3 8 10)
theorem t74092_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,6,0,4,8] [] [] t74092 = true := by
  decide +kernel
def t74091 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t74091_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,6,0,4,8] [9] [] t74091 = true := by
  decide +kernel
def t74090 : CertTree := (.branch false t113139 [(2,t113140),(7,t113141)])
theorem t74090_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,6,0,4,9] [] [] t74090 = true := by
  dsimp only [t74090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113139_ok,t113140_ok,t113141_ok]
  decide +kernel
def t74089 : CertTree := (.conflictDup 4 6 6 8)
theorem t74089_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,6,9,4,0] [] [] t74089 = true := by
  decide +kernel
def t74088 : CertTree := (.conflictDup 2 4 5 7)
theorem t74088_ok : checkTreeNode 11 72 10 [1,2,9,5,7,8,6,0,4,0] [] [] t74088 = true := by
  decide +kernel
def t74087 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74087_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,6,0,4,0] [9] [] t74087 = true := by
  decide +kernel
def t41578 : CertTree := (.branch false t74183 [(2,t74184),(4,t74185),(5,t74186)])
theorem t41578_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,8,7,4,6] [] [] t41578 = true := by
  dsimp only [t41578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74183_ok,t74184_ok,t74185_ok,t74186_ok]
  decide +kernel
def t41577 : CertTree := (.branch false t74179 [(2,t74180),(4,t74181),(6,t74182)])
theorem t41577_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,0,7,4,6] [] [] t41577 = true := by
  dsimp only [t41577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74179_ok,t74180_ok,t74181_ok,t74182_ok]
  decide +kernel
def t41576 : CertTree := (.branch false t74175 [(2,t74176),(5,t74177),(6,t74178)])
theorem t41576_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,0,7,4,6] [] [] t41576 = true := by
  dsimp only [t41576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74175_ok,t74176_ok,t74177_ok,t74178_ok]
  decide +kernel
def t41575 : CertTree := (.conflictDup 1 3 8 10)
theorem t41575_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,0,7,4,6] [] [] t41575 = true := by
  decide +kernel
def t41574 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41574_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,0,7,4,6] [8] [] t41574 = true := by
  decide +kernel
def t41573 : CertTree := (.branch false t74171 [(2,t74172),(4,t74173),(5,t74174)])
theorem t41573_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,8,4,6] [] [] t41573 = true := by
  dsimp only [t41573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74171_ok,t74172_ok,t74173_ok,t74174_ok]
  decide +kernel
def t41572 : CertTree := (.branch false t74167 [(2,t74168),(4,t74169),(7,t74170)])
theorem t41572_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,7,0,4,6] [] [] t41572 = true := by
  dsimp only [t41572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74167_ok,t74168_ok,t74169_ok,t74170_ok]
  decide +kernel
def t41571 : CertTree := (.branch false t74163 [(2,t74164),(5,t74165),(7,t74166)])
theorem t41571_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,7,0,4,6] [] [] t41571 = true := by
  dsimp only [t41571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74163_ok,t74164_ok,t74165_ok,t74166_ok]
  decide +kernel
def t41570 : CertTree := (.conflictDup 1 3 8 10)
theorem t41570_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,7,0,4,6] [] [] t41570 = true := by
  decide +kernel
def t41569 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t41569_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,0,4,6] [8] [] t41569 = true := by
  decide +kernel
def t41568 : CertTree := (.branch false t74159 [(2,t74160),(4,t74161),(6,t74162)])
theorem t41568_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,8,4,6] [] [] t41568 = true := by
  dsimp only [t41568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74159_ok,t74160_ok,t74161_ok,t74162_ok]
  decide +kernel
def t41567 : CertTree := (.branch false t74155 [(2,t74156),(4,t74157),(7,t74158)])
theorem t41567_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,8,0,4,6] [] [] t41567 = true := by
  dsimp only [t41567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74155_ok,t74156_ok,t74157_ok,t74158_ok]
  decide +kernel
def t41566 : CertTree := (.branch false t74151 [(2,t74152),(6,t74153),(7,t74154)])
theorem t41566_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,0,0,4,6] [] [] t41566 = true := by
  dsimp only [t41566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74151_ok,t74152_ok,t74153_ok,t74154_ok]
  decide +kernel
def t41565 : CertTree := (.conflictDup 1 3 8 10)
theorem t41565_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,0,0,4,6] [] [] t41565 = true := by
  decide +kernel
def t41564 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t41564_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,0,4,6] [8] [] t41564 = true := by
  decide +kernel
def t41563 : CertTree := (.conflictDup 3 5 7 9)
theorem t41563_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,8,4,6] [] [] t41563 = true := by
  decide +kernel
def t41562 : CertTree := (.branch false t74147 [(2,t74148),(5,t74149),(7,t74150)])
theorem t41562_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,8,0,4,6] [] [] t41562 = true := by
  dsimp only [t41562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74147_ok,t74148_ok,t74149_ok,t74150_ok]
  decide +kernel
def t41561 : CertTree := (.branch false t74143 [(2,t74144),(6,t74145),(7,t74146)])
theorem t41561_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,0,0,4,6] [] [] t41561 = true := by
  dsimp only [t41561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74143_ok,t74144_ok,t74145_ok,t74146_ok]
  decide +kernel
def t41560 : CertTree := (.conflictDup 1 3 8 10)
theorem t41560_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,0,0,4,6] [] [] t41560 = true := by
  decide +kernel
def t41559 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t41559_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,0,4,6] [8] [] t41559 = true := by
  decide +kernel
def t41558 : CertTree := (.branch false t74139 [(2,t74140),(4,t74141),(5,t74142)])
theorem t41558_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,8,6,4,7] [] [] t41558 = true := by
  dsimp only [t41558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74139_ok,t74140_ok,t74141_ok,t74142_ok]
  decide +kernel
def t41557 : CertTree := (.branch false t74135 [(2,t74136),(4,t74137),(6,t74138)])
theorem t41557_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,0,6,4,7] [] [] t41557 = true := by
  dsimp only [t41557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74135_ok,t74136_ok,t74137_ok,t74138_ok]
  decide +kernel
def t41556 : CertTree := (.branch false t74131 [(2,t74132),(5,t74133),(6,t74134)])
theorem t41556_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,0,6,4,7] [] [] t41556 = true := by
  dsimp only [t41556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74131_ok,t74132_ok,t74133_ok,t74134_ok]
  decide +kernel
def t41555 : CertTree := (.conflictDup 0 3 8 10)
theorem t41555_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,0,6,4,7] [] [] t41555 = true := by
  decide +kernel
def t41554 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41554_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,0,6,4,7] [8] [] t41554 = true := by
  decide +kernel
def t41553 : CertTree := (.branch false t74127 [(2,t74128),(4,t74129),(5,t74130)])
theorem t41553_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,6,4,8] [] [] t41553 = true := by
  dsimp only [t41553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74127_ok,t74128_ok,t74129_ok,t74130_ok]
  decide +kernel
def t41552 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41552_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,7,6,4,0] [] [] t41552 = true := by
  decide +kernel
def t41551 : CertTree := (.conflictDup 3 5 6 8)
theorem t41551_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,7,6,4,0] [] [] t41551 = true := by
  decide +kernel
def t41550 : CertTree := (.conflictDup 1 3 7 9)
theorem t41550_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,7,6,4,0] [] [] t41550 = true := by
  decide +kernel
def t41549 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41549_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,6,4,0] [8] [] t41549 = true := by
  decide +kernel
def t41548 : CertTree := (.branch false t74123 [(2,t74124),(4,t74125),(6,t74126)])
theorem t41548_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,6,4,8] [] [] t41548 = true := by
  dsimp only [t41548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74123_ok,t74124_ok,t74125_ok,t74126_ok]
  decide +kernel
def t41547 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41547_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,8,6,4,0] [] [] t41547 = true := by
  decide +kernel
def t41546 : CertTree := (.branch false t74119 [(2,t74120),(6,t74121),(9,t74122)])
theorem t41546_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,0,6,4,0] [] [] t41546 = true := by
  dsimp only [t41546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74119_ok,t74120_ok,t74121_ok,t74122_ok]
  decide +kernel
def t41545 : CertTree := (.conflictDup 1 3 7 9)
theorem t41545_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,0,6,4,0] [] [] t41545 = true := by
  decide +kernel
def t41544 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41544_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,6,4,0] [8] [] t41544 = true := by
  decide +kernel
def t41543 : CertTree := (.conflictDup 3 5 8 10)
theorem t41543_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,6,4,8] [] [] t41543 = true := by
  decide +kernel
def t41542 : CertTree := (.branch false t74115 [(2,t74116),(5,t74117),(9,t74118)])
theorem t41542_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,8,6,4,0] [] [] t41542 = true := by
  dsimp only [t41542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74115_ok,t74116_ok,t74117_ok,t74118_ok]
  decide +kernel
def t41541 : CertTree := (.branch false t74111 [(2,t74112),(6,t74113),(9,t74114)])
theorem t41541_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,0,6,4,0] [] [] t41541 = true := by
  dsimp only [t41541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74111_ok,t74112_ok,t74113_ok,t74114_ok]
  decide +kernel
def t41540 : CertTree := (.conflictDup 1 3 7 9)
theorem t41540_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,0,6,4,0] [] [] t41540 = true := by
  decide +kernel
def t41539 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41539_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,6,4,0] [8] [] t41539 = true := by
  decide +kernel
def t41538 : CertTree := (.branch false t74107 [(2,t74108),(4,t74109),(5,t74110)])
theorem t41538_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,8,4,7] [] [] t41538 = true := by
  dsimp only [t41538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74107_ok,t74108_ok,t74109_ok,t74110_ok]
  decide +kernel
def t41537 : CertTree := (.branch false t74103 [(2,t74104),(4,t74105),(7,t74106)])
theorem t41537_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,6,0,4,7] [] [] t41537 = true := by
  dsimp only [t41537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74103_ok,t74104_ok,t74105_ok,t74106_ok]
  decide +kernel
def t41536 : CertTree := (.branch false t74099 [(2,t74100),(5,t74101),(7,t74102)])
theorem t41536_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,6,0,4,7] [] [] t41536 = true := by
  dsimp only [t41536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74099_ok,t74100_ok,t74101_ok,t74102_ok]
  decide +kernel
def t41535 : CertTree := (.conflictDup 0 3 8 10)
theorem t41535_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,6,0,4,7] [] [] t41535 = true := by
  decide +kernel
def t41534 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t41534_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,0,4,7] [8] [] t41534 = true := by
  decide +kernel
def t41533 : CertTree := (.branch false t74095 [(2,t74096),(4,t74097),(5,t74098)])
theorem t41533_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,7,4,8] [] [] t41533 = true := by
  dsimp only [t41533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74095_ok,t74096_ok,t74097_ok,t74098_ok]
  decide +kernel
def t41532 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t41532_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,6,7,4,0] [] [] t41532 = true := by
  decide +kernel
def t41531 : CertTree := (.conflictDup 3 5 6 8)
theorem t41531_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,6,7,4,0] [] [] t41531 = true := by
  decide +kernel
def t41530 : CertTree := (.conflictDup 0 3 7 9)
theorem t41530_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,6,7,4,0] [] [] t41530 = true := by
  decide +kernel
def t41529 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41529_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,7,4,0] [8] [] t41529 = true := by
  decide +kernel
def t41528 : CertTree := (.branch false t74091 [(2,t74092),(4,t74093),(7,t74094)])
theorem t41528_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,6,0,4,8] [] [] t41528 = true := by
  dsimp only [t41528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74091_ok,t74092_ok,t74093_ok,t74094_ok]
  decide +kernel
def t41527 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t41527_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,6,8,4,0] [] [] t41527 = true := by
  decide +kernel
def t41526 : CertTree := (.conflictDup 3 5 5 7)
theorem t41526_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,6,0,4,0] [] [] t41526 = true := by
  decide +kernel
def t41525 : CertTree := (.conflictDup 2 4 5 7)
theorem t41525_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,6,0,4,0] [] [] t41525 = true := by
  decide +kernel
def t41524 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t41524_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,6,0,4,0] [8] [] t41524 = true := by
  decide +kernel
def t41523 : CertTree := (.conflictDup 3 5 8 10)
theorem t41523_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,6,0,4,8] [] [] t41523 = true := by
  decide +kernel
def t41522 : CertTree := (.conflictDup 3 5 7 9)
theorem t41522_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,6,8,4,0] [] [] t41522 = true := by
  decide +kernel
def t41521 : CertTree := (.branch false t74087 [(2,t74088),(7,t74089),(9,t74090)])
theorem t41521_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,6,0,4,0] [] [] t41521 = true := by
  dsimp only [t41521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74087_ok,t74088_ok,t74089_ok,t74090_ok]
  decide +kernel
def t41520 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41520_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,6,0,4,0] [] [] t41520 = true := by
  decide +kernel
def t41519 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41519_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,6,0,4,0] [8] [] t41519 = true := by
  decide +kernel
def t19895 : CertTree := (.branch false t41574 [(2,t41575),(4,t41576),(5,t41577),(6,t41578)])
theorem t19895_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,7,4,6] [] [] t19895 = true := by
  dsimp only [t19895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41574_ok,t41575_ok,t41576_ok,t41577_ok,t41578_ok]
  decide +kernel
def t19894 : CertTree := (.branch false t41569 [(2,t41570),(4,t41571),(5,t41572),(7,t41573)])
theorem t19894_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,7,0,4,6] [] [] t19894 = true := by
  dsimp only [t19894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41569_ok,t41570_ok,t41571_ok,t41572_ok,t41573_ok]
  decide +kernel
def t19893 : CertTree := (.branch false t41564 [(2,t41565),(4,t41566),(6,t41567),(7,t41568)])
theorem t19893_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,0,0,4,6] [] [] t19893 = true := by
  dsimp only [t19893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41564_ok,t41565_ok,t41566_ok,t41567_ok,t41568_ok]
  decide +kernel
def t19892 : CertTree := (.branch false t41559 [(2,t41560),(5,t41561),(6,t41562),(7,t41563)])
theorem t19892_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,0,0,4,6] [] [] t19892 = true := by
  dsimp only [t19892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41559_ok,t41560_ok,t41561_ok,t41562_ok,t41563_ok]
  decide +kernel
def t19891 : CertTree := (.conflictDup 0 3 8 10)
theorem t19891_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,0,0,4,6] [] [] t19891 = true := by
  decide +kernel
def t19890 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t19890_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,0,4,6] [7] [] t19890 = true := by
  decide +kernel
def t19889 : CertTree := (.branch false t41554 [(2,t41555),(4,t41556),(5,t41557),(6,t41558)])
theorem t19889_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,6,4,7] [] [] t19889 = true := by
  dsimp only [t19889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41554_ok,t41555_ok,t41556_ok,t41557_ok,t41558_ok]
  decide +kernel
def t19888 : CertTree := (.branch false t41549 [(2,t41550),(4,t41551),(5,t41552),(9,t41553)])
theorem t19888_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,7,6,4,0] [] [] t19888 = true := by
  dsimp only [t19888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41549_ok,t41550_ok,t41551_ok,t41552_ok,t41553_ok]
  decide +kernel
def t19887 : CertTree := (.branch false t41544 [(2,t41545),(4,t41546),(6,t41547),(9,t41548)])
theorem t19887_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,0,6,4,0] [] [] t19887 = true := by
  dsimp only [t19887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41544_ok,t41545_ok,t41546_ok,t41547_ok,t41548_ok]
  decide +kernel
def t19886 : CertTree := (.branch false t41539 [(2,t41540),(5,t41541),(6,t41542),(9,t41543)])
theorem t19886_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,0,6,4,0] [] [] t19886 = true := by
  dsimp only [t19886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41539_ok,t41540_ok,t41541_ok,t41542_ok,t41543_ok]
  decide +kernel
def t19885 : CertTree := (.conflictDup 0 3 7 9)
theorem t19885_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,0,6,4,0] [] [] t19885 = true := by
  decide +kernel
def t19884 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t19884_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,6,4,0] [7] [] t19884 = true := by
  decide +kernel
def t19883 : CertTree := (.branch false t41534 [(2,t41535),(4,t41536),(5,t41537),(7,t41538)])
theorem t19883_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,0,4,7] [] [] t19883 = true := by
  dsimp only [t19883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41534_ok,t41535_ok,t41536_ok,t41537_ok,t41538_ok]
  decide +kernel
def t19882 : CertTree := (.branch false t41529 [(2,t41530),(4,t41531),(5,t41532),(9,t41533)])
theorem t19882_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,7,4,0] [] [] t19882 = true := by
  dsimp only [t19882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41529_ok,t41530_ok,t41531_ok,t41532_ok,t41533_ok]
  decide +kernel
def t19881 : CertTree := (.branch false t41524 [(2,t41525),(4,t41526),(7,t41527),(9,t41528)])
theorem t19881_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,6,0,4,0] [] [] t19881 = true := by
  dsimp only [t19881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41524_ok,t41525_ok,t41526_ok,t41527_ok,t41528_ok]
  decide +kernel
def t19880 : CertTree := (.branch false t41519 [(2,t41520),(5,t41521),(7,t41522),(9,t41523)])
theorem t19880_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,6,0,4,0] [] [] t19880 = true := by
  dsimp only [t19880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41519_ok,t41520_ok,t41521_ok,t41522_ok,t41523_ok]
  decide +kernel
def t19879 : CertTree := (.dual 10000 [(294,p 0xa94a49529071e78a520528c2944),(1471,p 0x2a529254841c79e2948),(588,p 0x2a529229081e314a),(294,p 0x2a529225081a294a),(882,p 0x1529491a294a)] [])
theorem t19879_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,6,0,4,0] [] [] t19879 = true := by
  decide +kernel
def t19878 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t19878_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,0,4,0] [7] [] t19878 = true := by
  decide +kernel
def t7137 : CertTree := (.dual 10000 [(1111,p 0x2a52925533c731468a41852082902),(2222,p 0x54a52489e318c),(2223,p 0xa52889e318c)] [])
theorem t7137_ok : checkTreeNode 11 72 7 [1,2,6,0,5,0,0,0,4,0] [] [] t7137 = true := by
  decide +kernel
def t7136 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t7136_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,0,4,0] [6] [] t7136 = true := by
  decide +kernel
def t7135 : CertTree := (.branch false t19890 [(2,t19891),(4,t19892),(5,t19893),(6,t19894),(7,t19895)])
theorem t7135_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,0,4,6] [] [] t7135 = true := by
  dsimp only [t7135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19890_ok,t19891_ok,t19892_ok,t19893_ok,t19894_ok,t19895_ok]
  decide +kernel
def t7134 : CertTree := (.branch false t19884 [(2,t19885),(4,t19886),(5,t19887),(6,t19888),(9,t19889)])
theorem t7134_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,6,4,0] [] [] t7134 = true := by
  dsimp only [t7134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19884_ok,t19885_ok,t19886_ok,t19887_ok,t19888_ok,t19889_ok]
  decide +kernel
def t7133 : CertTree := (.branch false t19878 [(2,t19879),(4,t19880),(5,t19881),(7,t19882),(9,t19883)])
theorem t7133_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,6,0,4,0] [] [] t7133 = true := by
  dsimp only [t7133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19878_ok,t19879_ok,t19880_ok,t19881_ok,t19882_ok,t19883_ok]
  decide +kernel
end Pure11L72
