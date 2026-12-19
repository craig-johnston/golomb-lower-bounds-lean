import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210213 : CertTree := (.conflictDup 2 4 8 10)
theorem t210213_ok : checkTreeNode 12 85 17 [1,2,12,8,10,11,6,7,16,4,5] [] [] t210213 = true := by
  decide +kernel
def t210212 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210212_ok : checkTreeNode 12 85 17 [1,2,12,8,10,11,6,7,0,4,5] [16] [] t210212 = true := by
  decide +kernel
def t208180 : CertTree := (.branch false t210212 [(8,t210213)])
theorem t208180_ok : checkTreeNode 12 85 16 [1,2,12,8,10,11,6,7,0,4,5] [] [] t208180 = true := by
  dsimp only [t208180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210212_ok,t210213_ok]
  decide +kernel
def t201743 : CertTree := (.advance 0 3 t208180)
theorem t201743_ok : checkTreeNode 12 85 15 [1,2,12,8,10,11,6,7,0,4,5] [] [] t201743 = true := by
  dsimp only [t201743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208180_ok]
  decide +kernel
def t201742 : CertTree := (.conflictDup 3 6 6 9)
theorem t201742_ok : checkTreeNode 12 85 15 [1,2,0,10,11,7,6,14,8,4,5] [] [] t201742 = true := by
  decide +kernel
def t201741 : CertTree := (.conflictDup 0 3 8 11)
theorem t201741_ok : checkTreeNode 12 85 15 [1,2,14,10,11,7,6,0,8,4,5] [] [] t201741 = true := by
  decide +kernel
def t201740 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201740_ok : checkTreeNode 12 85 15 [1,2,0,10,11,7,6,0,8,4,5] [14] [] t201740 = true := by
  decide +kernel
def t186903 : CertTree := (.conflictDup 4 7 7 10)
theorem t186903_ok : checkTreeNode 12 85 14 [1,2,0,12,10,8,6,13,7,4,5] [] [] t186903 = true := by
  decide +kernel
def t186902 : CertTree := (.conflictDup 0 3 8 11)
theorem t186902_ok : checkTreeNode 12 85 14 [1,2,13,12,10,8,6,0,7,4,5] [] [] t186902 = true := by
  decide +kernel
def t186901 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186901_ok : checkTreeNode 12 85 14 [1,2,0,12,10,8,6,0,7,4,5] [13] [] t186901 = true := by
  decide +kernel
def t186900 : CertTree := (.conflictDup 4 6 7 9)
theorem t186900_ok : checkTreeNode 12 85 14 [1,2,0,10,12,8,6,13,7,4,5] [] [] t186900 = true := by
  decide +kernel
def t186899 : CertTree := (.conflictDup 0 3 8 11)
theorem t186899_ok : checkTreeNode 12 85 14 [1,2,13,10,12,8,6,0,7,4,5] [] [] t186899 = true := by
  decide +kernel
def t186898 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186898_ok : checkTreeNode 12 85 14 [1,2,0,10,12,8,6,0,7,4,5] [13] [] t186898 = true := by
  decide +kernel
def t186897 : CertTree := (.advance 1 3 t201743)
theorem t186897_ok : checkTreeNode 12 85 14 [1,2,12,8,10,11,6,7,0,4,5] [] [] t186897 = true := by
  dsimp only [t186897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201743_ok]
  decide +kernel
def t186896 : CertTree := (.branch false t201740 [(2,t201741),(7,t201742)])
theorem t186896_ok : checkTreeNode 12 85 14 [1,2,0,10,11,7,6,0,8,4,5] [] [] t186896 = true := by
  dsimp only [t186896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201740_ok,t201741_ok,t201742_ok]
  decide +kernel
def t158492 : CertTree := (.conflictDup 4 6 6 8)
theorem t158492_ok : checkTreeNode 12 85 13 [1,2,0,0,10,8,6,12,7,4,5] [] [] t158492 = true := by
  decide +kernel
def t158491 : CertTree := (.branch false t186901 [(2,t186902),(7,t186903)])
theorem t158491_ok : checkTreeNode 12 85 13 [1,2,0,12,10,8,6,0,7,4,5] [] [] t158491 = true := by
  dsimp only [t158491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186901_ok,t186902_ok,t186903_ok]
  decide +kernel
def t158490 : CertTree := (.conflictDup 1 3 5 7)
theorem t158490_ok : checkTreeNode 12 85 13 [1,2,12,0,10,8,6,0,7,4,5] [] [] t158490 = true := by
  decide +kernel
def t158489 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t158489_ok : checkTreeNode 12 85 13 [1,2,0,0,10,8,6,0,7,4,5] [12] [] t158489 = true := by
  decide +kernel
def t158488 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t158488_ok : checkTreeNode 12 85 13 [1,2,0,10,0,8,6,12,7,4,5] [] [] t158488 = true := by
  decide +kernel
def t158487 : CertTree := (.branch false t186898 [(2,t186899),(7,t186900)])
theorem t158487_ok : checkTreeNode 12 85 13 [1,2,0,10,12,8,6,0,7,4,5] [] [] t158487 = true := by
  dsimp only [t158487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186898_ok,t186899_ok,t186900_ok]
  decide +kernel
def t158486 : CertTree := (.conflictDup 1 3 5 7)
theorem t158486_ok : checkTreeNode 12 85 13 [1,2,12,10,0,8,6,0,7,4,5] [] [] t158486 = true := by
  decide +kernel
def t158485 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158485_ok : checkTreeNode 12 85 13 [1,2,0,10,0,8,6,0,7,4,5] [12] [] t158485 = true := by
  decide +kernel
def t158484 : CertTree := (.conflictDup 3 5 6 8)
theorem t158484_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,6,12,7,4,5] [] [] t158484 = true := by
  decide +kernel
def t158483 : CertTree := (.conflictDup 3 5 5 7)
theorem t158483_ok : checkTreeNode 12 85 13 [1,2,0,10,8,12,6,0,7,4,5] [] [] t158483 = true := by
  decide +kernel
def t158482 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t158482_ok : checkTreeNode 12 85 13 [1,2,12,10,8,0,6,0,7,4,5] [] [] t158482 = true := by
  decide +kernel
def t158481 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158481_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,6,0,7,4,5] [12] [] t158481 = true := by
  decide +kernel
def t158480 : CertTree := (.conflictDup 3 5 6 8)
theorem t158480_ok : checkTreeNode 12 85 13 [1,2,0,8,10,0,6,12,7,4,5] [] [] t158480 = true := by
  decide +kernel
def t158479 : CertTree := (.conflictDup 3 5 5 7)
theorem t158479_ok : checkTreeNode 12 85 13 [1,2,0,8,10,12,6,0,7,4,5] [] [] t158479 = true := by
  decide +kernel
def t158478 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t158478_ok : checkTreeNode 12 85 13 [1,2,12,8,10,0,6,0,7,4,5] [] [] t158478 = true := by
  decide +kernel
def t158477 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158477_ok : checkTreeNode 12 85 13 [1,2,0,8,10,0,6,0,7,4,5] [12] [] t158477 = true := by
  decide +kernel
def t158476 : CertTree := (.conflictDup 5 7 8 10)
theorem t158476_ok : checkTreeNode 12 85 13 [1,2,0,11,8,10,6,7,12,4,5] [] [] t158476 = true := by
  decide +kernel
def t158475 : CertTree := (.conflictDup 2 4 5 8)
theorem t158475_ok : checkTreeNode 12 85 13 [1,2,12,11,8,10,6,7,0,4,5] [] [] t158475 = true := by
  decide +kernel
def t158474 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158474_ok : checkTreeNode 12 85 13 [1,2,0,11,8,10,6,7,0,4,5] [12] [] t158474 = true := by
  decide +kernel
def t158473 : CertTree := (.conflictDup 4 6 7 9)
theorem t158473_ok : checkTreeNode 12 85 13 [1,2,0,10,8,11,6,7,12,4,5] [] [] t158473 = true := by
  decide +kernel
def t158472 : CertTree := (.conflictDup 1 4 5 8)
theorem t158472_ok : checkTreeNode 12 85 13 [1,2,12,10,8,11,6,7,0,4,5] [] [] t158472 = true := by
  decide +kernel
def t158471 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158471_ok : checkTreeNode 12 85 13 [1,2,0,10,8,11,6,7,0,4,5] [12] [] t158471 = true := by
  decide +kernel
def t158470 : CertTree := (.conflictDup 4 6 8 11)
theorem t158470_ok : checkTreeNode 12 85 13 [1,2,0,8,11,10,6,7,12,4,5] [] [] t158470 = true := by
  decide +kernel
def t158469 : CertTree := (.conflictDup 0 4 5 8)
theorem t158469_ok : checkTreeNode 12 85 13 [1,2,12,8,11,10,6,7,0,4,5] [] [] t158469 = true := by
  decide +kernel
def t158468 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158468_ok : checkTreeNode 12 85 13 [1,2,0,8,11,10,6,7,0,4,5] [12] [] t158468 = true := by
  decide +kernel
def t158467 : CertTree := (.conflictDup 4 6 8 11)
theorem t158467_ok : checkTreeNode 12 85 13 [1,2,0,8,10,11,6,7,12,4,5] [] [] t158467 = true := by
  decide +kernel
def t158466 : CertTree := (.advance 6 8 t186897)
theorem t158466_ok : checkTreeNode 12 85 13 [1,2,12,8,10,11,6,7,0,4,5] [] [] t158466 = true := by
  dsimp only [t158466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186897_ok]
  decide +kernel
def t158465 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158465_ok : checkTreeNode 12 85 13 [1,2,0,8,10,11,6,7,0,4,5] [12] [] t158465 = true := by
  decide +kernel
def t158464 : CertTree := (.advance 5 7 t186896)
theorem t158464_ok : checkTreeNode 12 85 13 [1,2,0,10,11,7,6,0,8,4,5] [] [] t158464 = true := by
  dsimp only [t158464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186896_ok]
  decide +kernel
def t158463 : CertTree := (.conflictDup 4 7 8 11)
theorem t158463_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,6,10,12,4,5] [] [] t158463 = true := by
  decide +kernel
def t158462 : CertTree := (.conflictDup 2 4 5 8)
theorem t158462_ok : checkTreeNode 12 85 13 [1,2,12,11,8,7,6,10,0,4,5] [] [] t158462 = true := by
  decide +kernel
def t158461 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158461_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,6,10,0,4,5] [12] [] t158461 = true := by
  decide +kernel
def t158460 : CertTree := (.conflictDup 4 7 8 11)
theorem t158460_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,6,11,12,4,5] [] [] t158460 = true := by
  decide +kernel
def t158459 : CertTree := (.conflictDup 1 4 5 8)
theorem t158459_ok : checkTreeNode 12 85 13 [1,2,12,10,8,7,6,11,0,4,5] [] [] t158459 = true := by
  decide +kernel
def t158458 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158458_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,6,11,0,4,5] [12] [] t158458 = true := by
  decide +kernel
def t158457 : CertTree := (.conflictDup 4 6 8 11)
theorem t158457_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,6,11,10,4,5] [] [] t158457 = true := by
  decide +kernel
def t158456 : CertTree := (.conflictDup 1 3 8 10)
theorem t158456_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,6,11,10,4,5] [] [] t158456 = true := by
  decide +kernel
def t158455 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158455_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,6,11,10,4,5] [12] [] t158455 = true := by
  decide +kernel
def t158454 : CertTree := (.conflictDup 3 5 8 11)
theorem t158454_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,6,10,11,4,5] [] [] t158454 = true := by
  decide +kernel
def t158453 : CertTree := (.conflictDup 2 4 8 11)
theorem t158453_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,6,10,11,4,5] [] [] t158453 = true := by
  decide +kernel
def t158452 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158452_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,6,10,11,4,5] [12] [] t158452 = true := by
  decide +kernel
def t158451 : CertTree := (.conflictDup 6 8 8 10)
theorem t158451_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,6,10,12,4,5] [] [] t158451 = true := by
  decide +kernel
def t158450 : CertTree := (.conflictDup 0 4 5 8)
theorem t158450_ok : checkTreeNode 12 85 13 [1,2,12,8,11,7,6,10,0,4,5] [] [] t158450 = true := by
  decide +kernel
def t158449 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158449_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,6,10,0,4,5] [12] [] t158449 = true := by
  decide +kernel
def t158448 : CertTree := (.conflictDup 4 7 7 9)
theorem t158448_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,6,12,11,4,5] [] [] t158448 = true := by
  decide +kernel
def t158447 : CertTree := (.conflictDup 2 4 8 11)
theorem t158447_ok : checkTreeNode 12 85 13 [1,2,12,8,10,7,6,0,11,4,5] [] [] t158447 = true := by
  decide +kernel
def t158446 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158446_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,6,0,11,4,5] [12] [] t158446 = true := by
  decide +kernel
def t158445 : CertTree := (.conflictDup 5 7 8 10)
theorem t158445_ok : checkTreeNode 12 85 13 [1,2,0,11,7,10,6,8,12,4,5] [] [] t158445 = true := by
  decide +kernel
def t158444 : CertTree := (.conflictDup 1 3 6 8)
theorem t158444_ok : checkTreeNode 12 85 13 [1,2,12,11,7,10,6,8,0,4,5] [] [] t158444 = true := by
  decide +kernel
def t158443 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158443_ok : checkTreeNode 12 85 13 [1,2,0,11,7,10,6,8,0,4,5] [12] [] t158443 = true := by
  decide +kernel
def t158442 : CertTree := (.conflictDup 4 6 7 9)
theorem t158442_ok : checkTreeNode 12 85 13 [1,2,0,10,7,12,6,8,11,4,5] [] [] t158442 = true := by
  decide +kernel
def t158441 : CertTree := (.conflictDup 0 3 8 10)
theorem t158441_ok : checkTreeNode 12 85 13 [1,2,12,10,7,0,6,8,11,4,5] [] [] t158441 = true := by
  decide +kernel
def t158440 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158440_ok : checkTreeNode 12 85 13 [1,2,0,10,7,0,6,8,11,4,5] [12] [] t158440 = true := by
  decide +kernel
def t158439 : CertTree := (.conflictDup 4 7 8 11)
theorem t158439_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,6,10,12,4,5] [] [] t158439 = true := by
  decide +kernel
def t158438 : CertTree := (.conflictDup 1 3 5 7)
theorem t158438_ok : checkTreeNode 12 85 13 [1,2,12,11,7,8,6,10,0,4,5] [] [] t158438 = true := by
  decide +kernel
def t158437 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158437_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,6,10,0,4,5] [12] [] t158437 = true := by
  decide +kernel
def t158436 : CertTree := (.conflictDup 4 6 8 11)
theorem t158436_ok : checkTreeNode 12 85 13 [1,2,0,8,7,12,6,11,10,4,5] [] [] t158436 = true := by
  decide +kernel
def t158435 : CertTree := (.conflictDup 1 3 8 10)
theorem t158435_ok : checkTreeNode 12 85 13 [1,2,12,8,7,0,6,11,10,4,5] [] [] t158435 = true := by
  decide +kernel
def t158434 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158434_ok : checkTreeNode 12 85 13 [1,2,0,8,7,0,6,11,10,4,5] [12] [] t158434 = true := by
  decide +kernel
def t158433 : CertTree := (.conflictDup 3 6 7 10)
theorem t158433_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,6,12,10,4,5] [] [] t158433 = true := by
  decide +kernel
def t158432 : CertTree := (.conflictDup 1 3 8 10)
theorem t158432_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,6,0,10,4,5] [] [] t158432 = true := by
  decide +kernel
def t158431 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158431_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,6,0,10,4,5] [12] [] t158431 = true := by
  decide +kernel
def t158430 : CertTree := (.conflictDup 6 8 8 10)
theorem t158430_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,6,10,12,4,5] [] [] t158430 = true := by
  decide +kernel
def t158429 : CertTree := (.conflictDup 2 5 5 8)
theorem t158429_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,6,10,0,4,5] [] [] t158429 = true := by
  decide +kernel
def t158428 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158428_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,6,10,0,4,5] [12] [] t158428 = true := by
  decide +kernel
def t119162 : CertTree := (.branch false t158489 [(2,t158490),(3,t158491),(7,t158492)])
theorem t119162_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,6,0,7,4,5] [] [] t119162 = true := by
  dsimp only [t119162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158489_ok,t158490_ok,t158491_ok,t158492_ok]
  decide +kernel
def t119161 : CertTree := (.branch false t158485 [(2,t158486),(4,t158487),(7,t158488)])
theorem t119161_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,0,7,4,5] [] [] t119161 = true := by
  dsimp only [t119161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158485_ok,t158486_ok,t158487_ok,t158488_ok]
  decide +kernel
def t119160 : CertTree := (.branch false t158481 [(2,t158482),(5,t158483),(7,t158484)])
theorem t119160_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,0,7,4,5] [] [] t119160 = true := by
  dsimp only [t119160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158481_ok,t158482_ok,t158483_ok,t158484_ok]
  decide +kernel
def t119159 : CertTree := (.branch false t158477 [(2,t158478),(5,t158479),(7,t158480)])
theorem t119159_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,6,0,7,4,5] [] [] t119159 = true := by
  dsimp only [t119159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158477_ok,t158478_ok,t158479_ok,t158480_ok]
  decide +kernel
def t119158 : CertTree := (.conflictDup 4 6 7 9)
theorem t119158_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,6,7,11,4,5] [] [] t119158 = true := by
  decide +kernel
def t119157 : CertTree := (.conflictDup 3 5 5 8)
theorem t119157_ok : checkTreeNode 12 85 12 [1,2,0,11,10,8,6,7,0,4,5] [] [] t119157 = true := by
  decide +kernel
def t119156 : CertTree := (.conflictDup 1 3 6 8)
theorem t119156_ok : checkTreeNode 12 85 12 [1,2,11,0,10,8,6,7,0,4,5] [] [] t119156 = true := by
  decide +kernel
def t119155 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119155_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,6,7,0,4,5] [11] [] t119155 = true := by
  decide +kernel
def t119154 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t119154_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,7,11,4,5] [] [] t119154 = true := by
  decide +kernel
def t119153 : CertTree := (.conflictDup 3 5 5 8)
theorem t119153_ok : checkTreeNode 12 85 12 [1,2,0,10,11,8,6,7,0,4,5] [] [] t119153 = true := by
  decide +kernel
def t119152 : CertTree := (.conflictDup 1 3 6 8)
theorem t119152_ok : checkTreeNode 12 85 12 [1,2,11,10,0,8,6,7,0,4,5] [] [] t119152 = true := by
  decide +kernel
def t119151 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119151_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,7,0,4,5] [11] [] t119151 = true := by
  decide +kernel
def t119150 : CertTree := (.conflictDup 4 6 7 9)
theorem t119150_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,6,7,11,4,5] [] [] t119150 = true := by
  decide +kernel
def t119149 : CertTree := (.branch false t158474 [(2,t158475),(8,t158476)])
theorem t119149_ok : checkTreeNode 12 85 12 [1,2,0,11,8,10,6,7,0,4,5] [] [] t119149 = true := by
  dsimp only [t119149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158474_ok,t158475_ok,t158476_ok]
  decide +kernel
def t119148 : CertTree := (.conflictDup 1 3 6 8)
theorem t119148_ok : checkTreeNode 12 85 12 [1,2,11,0,8,10,6,7,0,4,5] [] [] t119148 = true := by
  decide +kernel
def t119147 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119147_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,6,7,0,4,5] [11] [] t119147 = true := by
  decide +kernel
def t119146 : CertTree := (.conflictDup 3 5 7 9)
theorem t119146_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,7,11,4,5] [] [] t119146 = true := by
  decide +kernel
def t119145 : CertTree := (.branch false t158471 [(2,t158472),(8,t158473)])
theorem t119145_ok : checkTreeNode 12 85 12 [1,2,0,10,8,11,6,7,0,4,5] [] [] t119145 = true := by
  dsimp only [t119145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158471_ok,t158472_ok,t158473_ok]
  decide +kernel
def t119144 : CertTree := (.conflictDup 1 3 6 8)
theorem t119144_ok : checkTreeNode 12 85 12 [1,2,11,10,8,0,6,7,0,4,5] [] [] t119144 = true := by
  decide +kernel
def t119143 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119143_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,7,0,4,5] [11] [] t119143 = true := by
  decide +kernel
def t119142 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t119142_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,6,7,11,4,5] [] [] t119142 = true := by
  decide +kernel
def t119141 : CertTree := (.branch false t158468 [(2,t158469),(8,t158470)])
theorem t119141_ok : checkTreeNode 12 85 12 [1,2,0,8,11,10,6,7,0,4,5] [] [] t119141 = true := by
  dsimp only [t119141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158468_ok,t158469_ok,t158470_ok]
  decide +kernel
def t119140 : CertTree := (.conflictDup 1 3 6 8)
theorem t119140_ok : checkTreeNode 12 85 12 [1,2,11,8,0,10,6,7,0,4,5] [] [] t119140 = true := by
  decide +kernel
def t119139 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119139_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,6,7,0,4,5] [11] [] t119139 = true := by
  decide +kernel
def t119138 : CertTree := (.conflictDup 3 5 7 9)
theorem t119138_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,6,7,11,4,5] [] [] t119138 = true := by
  decide +kernel
def t119137 : CertTree := (.branch false t158465 [(2,t158466),(8,t158467)])
theorem t119137_ok : checkTreeNode 12 85 12 [1,2,0,8,10,11,6,7,0,4,5] [] [] t119137 = true := by
  dsimp only [t119137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158465_ok,t158466_ok,t158467_ok]
  decide +kernel
def t119136 : CertTree := (.conflictDup 1 3 6 8)
theorem t119136_ok : checkTreeNode 12 85 12 [1,2,11,8,10,0,6,7,0,4,5] [] [] t119136 = true := by
  decide +kernel
def t119135 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119135_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,6,7,0,4,5] [11] [] t119135 = true := by
  decide +kernel
def t119134 : CertTree := (.conflictDup 6 8 8 11)
theorem t119134_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,6,11,8,4,5] [] [] t119134 = true := by
  decide +kernel
def t119133 : CertTree := (.advance 8 10 t158464)
theorem t119133_ok : checkTreeNode 12 85 12 [1,2,0,10,11,7,6,0,8,4,5] [] [] t119133 = true := by
  dsimp only [t119133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158464_ok]
  decide +kernel
def t119132 : CertTree := (.conflictDup 1 3 5 7)
theorem t119132_ok : checkTreeNode 12 85 12 [1,2,11,10,0,7,6,0,8,4,5] [] [] t119132 = true := by
  decide +kernel
def t119131 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119131_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,6,0,8,4,5] [11] [] t119131 = true := by
  decide +kernel
def t119130 : CertTree := (.conflictDup 4 7 7 10)
theorem t119130_ok : checkTreeNode 12 85 12 [1,2,0,0,10,7,6,8,11,4,5] [] [] t119130 = true := by
  decide +kernel
def t119129 : CertTree := (.conflictDup 3 5 5 8)
theorem t119129_ok : checkTreeNode 12 85 12 [1,2,0,11,10,7,6,8,0,4,5] [] [] t119129 = true := by
  decide +kernel
def t119128 : CertTree := (.conflictDup 0 3 6 8)
theorem t119128_ok : checkTreeNode 12 85 12 [1,2,11,0,10,7,6,8,0,4,5] [] [] t119128 = true := by
  decide +kernel
def t119127 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119127_ok : checkTreeNode 12 85 12 [1,2,0,0,10,7,6,8,0,4,5] [11] [] t119127 = true := by
  decide +kernel
def t119126 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t119126_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,6,8,11,4,5] [] [] t119126 = true := by
  decide +kernel
def t119125 : CertTree := (.conflictDup 3 5 5 8)
theorem t119125_ok : checkTreeNode 12 85 12 [1,2,0,10,11,7,6,8,0,4,5] [] [] t119125 = true := by
  decide +kernel
def t119124 : CertTree := (.conflictDup 0 3 6 8)
theorem t119124_ok : checkTreeNode 12 85 12 [1,2,11,10,0,7,6,8,0,4,5] [] [] t119124 = true := by
  decide +kernel
def t119123 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119123_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,6,8,0,4,5] [11] [] t119123 = true := by
  decide +kernel
def t119122 : CertTree := (.conflictDup 4 7 7 9)
theorem t119122_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,6,11,10,4,5] [] [] t119122 = true := by
  decide +kernel
def t119121 : CertTree := (.conflictDup 3 5 8 11)
theorem t119121_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,6,0,10,4,5] [] [] t119121 = true := by
  decide +kernel
def t119120 : CertTree := (.conflictDup 0 3 8 10)
theorem t119120_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,6,0,10,4,5] [] [] t119120 = true := by
  decide +kernel
def t119119 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t119119_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,6,0,10,4,5] [11] [] t119119 = true := by
  decide +kernel
def t119118 : CertTree := (.conflictDup 4 6 8 10)
theorem t119118_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,6,10,11,4,5] [] [] t119118 = true := by
  decide +kernel
def t119117 : CertTree := (.branch false t158461 [(2,t158462),(8,t158463)])
theorem t119117_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,6,10,0,4,5] [] [] t119117 = true := by
  dsimp only [t119117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158461_ok,t158462_ok,t158463_ok]
  decide +kernel
def t119116 : CertTree := (.conflictDup 1 3 5 7)
theorem t119116_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,6,10,0,4,5] [] [] t119116 = true := by
  decide +kernel
def t119115 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119115_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,6,10,0,4,5] [11] [] t119115 = true := by
  decide +kernel
def t119114 : CertTree := (.conflictDup 4 6 8 10)
theorem t119114_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,6,0,11,4,5] [] [] t119114 = true := by
  decide +kernel
def t119113 : CertTree := (.branch false t158458 [(2,t158459),(8,t158460)])
theorem t119113_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,6,11,0,4,5] [] [] t119113 = true := by
  dsimp only [t119113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158458_ok,t158459_ok,t158460_ok]
  decide +kernel
def t119112 : CertTree := (.conflictDup 1 3 5 7)
theorem t119112_ok : checkTreeNode 12 85 12 [1,2,11,10,8,7,6,0,0,4,5] [] [] t119112 = true := by
  decide +kernel
def t119111 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119111_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,6,0,0,4,5] [11] [] t119111 = true := by
  decide +kernel
def t119110 : CertTree := (.branch false t158455 [(2,t158456),(4,t158457)])
theorem t119110_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,6,11,10,4,5] [] [] t119110 = true := by
  dsimp only [t119110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158455_ok,t158456_ok,t158457_ok]
  decide +kernel
def t119109 : CertTree := (.conflictDup 3 5 8 11)
theorem t119109_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,6,0,10,4,5] [] [] t119109 = true := by
  decide +kernel
def t119108 : CertTree := (.conflictDup 2 4 8 11)
theorem t119108_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,6,0,10,4,5] [] [] t119108 = true := by
  decide +kernel
def t119107 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119107_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,6,0,10,4,5] [11] [] t119107 = true := by
  decide +kernel
def t119106 : CertTree := (.branch false t158452 [(2,t158453),(4,t158454)])
theorem t119106_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,6,10,11,4,5] [] [] t119106 = true := by
  dsimp only [t119106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158452_ok,t158453_ok,t158454_ok]
  decide +kernel
def t119105 : CertTree := (.branch false t158449 [(2,t158450),(8,t158451)])
theorem t119105_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,6,10,0,4,5] [] [] t119105 = true := by
  dsimp only [t119105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158449_ok,t158450_ok,t158451_ok]
  decide +kernel
def t119104 : CertTree := (.conflictDup 1 3 5 7)
theorem t119104_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,6,10,0,4,5] [] [] t119104 = true := by
  decide +kernel
def t119103 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119103_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,6,10,0,4,5] [11] [] t119103 = true := by
  decide +kernel
def t119102 : CertTree := (.branch false t158446 [(2,t158447),(7,t158448)])
theorem t119102_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,6,0,11,4,5] [] [] t119102 = true := by
  dsimp only [t119102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158446_ok,t158447_ok,t158448_ok]
  decide +kernel
def t119101 : CertTree := (.conflictDup 4 6 6 8)
theorem t119101_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,6,11,0,4,5] [] [] t119101 = true := by
  decide +kernel
def t119100 : CertTree := (.conflictDup 1 3 5 7)
theorem t119100_ok : checkTreeNode 12 85 12 [1,2,11,8,10,7,6,0,0,4,5] [] [] t119100 = true := by
  decide +kernel
def t119099 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119099_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,6,0,0,4,5] [11] [] t119099 = true := by
  decide +kernel
def t119098 : CertTree := (.conflictDup 5 7 8 11)
theorem t119098_ok : checkTreeNode 12 85 12 [1,2,0,0,7,11,6,10,8,4,5] [] [] t119098 = true := by
  decide +kernel
def t119097 : CertTree := (.conflictDup 3 5 7 9)
theorem t119097_ok : checkTreeNode 12 85 12 [1,2,0,11,7,0,6,10,8,4,5] [] [] t119097 = true := by
  decide +kernel
def t119096 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t119096_ok : checkTreeNode 12 85 12 [1,2,11,0,7,0,6,10,8,4,5] [] [] t119096 = true := by
  decide +kernel
def t119095 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t119095_ok : checkTreeNode 12 85 12 [1,2,0,0,7,0,6,10,8,4,5] [11] [] t119095 = true := by
  decide +kernel
def t119094 : CertTree := (.conflictDup 4 7 7 10)
theorem t119094_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,6,8,11,4,5] [] [] t119094 = true := by
  decide +kernel
def t119093 : CertTree := (.branch false t158443 [(2,t158444),(8,t158445)])
theorem t119093_ok : checkTreeNode 12 85 12 [1,2,0,11,7,10,6,8,0,4,5] [] [] t119093 = true := by
  dsimp only [t119093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158443_ok,t158444_ok,t158445_ok]
  decide +kernel
def t119092 : CertTree := (.conflictDup 0 3 6 8)
theorem t119092_ok : checkTreeNode 12 85 12 [1,2,11,0,7,10,6,8,0,4,5] [] [] t119092 = true := by
  decide +kernel
def t119091 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119091_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,6,8,0,4,5] [11] [] t119091 = true := by
  decide +kernel
def t119090 : CertTree := (.branch false t158440 [(2,t158441),(5,t158442)])
theorem t119090_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,6,8,11,4,5] [] [] t119090 = true := by
  dsimp only [t119090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158440_ok,t158441_ok,t158442_ok]
  decide +kernel
def t119089 : CertTree := (.conflictDup 3 5 5 7)
theorem t119089_ok : checkTreeNode 12 85 12 [1,2,0,10,7,11,6,8,0,4,5] [] [] t119089 = true := by
  decide +kernel
def t119088 : CertTree := (.conflictDup 0 3 6 8)
theorem t119088_ok : checkTreeNode 12 85 12 [1,2,11,10,7,0,6,8,0,4,5] [] [] t119088 = true := by
  decide +kernel
def t119087 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119087_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,6,8,0,4,5] [11] [] t119087 = true := by
  decide +kernel
def t119086 : CertTree := (.conflictDup 4 6 8 10)
theorem t119086_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,6,10,11,4,5] [] [] t119086 = true := by
  decide +kernel
def t119085 : CertTree := (.branch false t158437 [(2,t158438),(8,t158439)])
theorem t119085_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,6,10,0,4,5] [] [] t119085 = true := by
  dsimp only [t119085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158437_ok,t158438_ok,t158439_ok]
  decide +kernel
def t119084 : CertTree := (.conflictDup 0 3 5 7)
theorem t119084_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,6,10,0,4,5] [] [] t119084 = true := by
  decide +kernel
def t119083 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119083_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,6,10,0,4,5] [11] [] t119083 = true := by
  decide +kernel
def t119082 : CertTree := (.conflictDup 4 6 8 10)
theorem t119082_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,6,0,11,4,5] [] [] t119082 = true := by
  decide +kernel
def t119081 : CertTree := (.conflictDup 3 5 6 8)
theorem t119081_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,6,11,0,4,5] [] [] t119081 = true := by
  decide +kernel
def t119080 : CertTree := (.conflictDup 0 3 5 7)
theorem t119080_ok : checkTreeNode 12 85 12 [1,2,11,10,7,8,6,0,0,4,5] [] [] t119080 = true := by
  decide +kernel
def t119079 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119079_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,6,0,0,4,5] [11] [] t119079 = true := by
  decide +kernel
def t119078 : CertTree := (.branch false t158434 [(2,t158435),(5,t158436)])
theorem t119078_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,6,11,10,4,5] [] [] t119078 = true := by
  dsimp only [t119078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158434_ok,t158435_ok,t158436_ok]
  decide +kernel
def t119077 : CertTree := (.branch false t158431 [(2,t158432),(7,t158433)])
theorem t119077_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,6,0,10,4,5] [] [] t119077 = true := by
  dsimp only [t119077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158431_ok,t158432_ok,t158433_ok]
  decide +kernel
def t119076 : CertTree := (.conflictDup 2 4 8 11)
theorem t119076_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,6,0,10,4,5] [] [] t119076 = true := by
  decide +kernel
def t119075 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119075_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,6,0,10,4,5] [11] [] t119075 = true := by
  decide +kernel
def t119074 : CertTree := (.conflictDup 3 5 8 10)
theorem t119074_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,6,10,11,4,5] [] [] t119074 = true := by
  decide +kernel
def t119073 : CertTree := (.branch false t158428 [(2,t158429),(8,t158430)])
theorem t119073_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,6,10,0,4,5] [] [] t119073 = true := by
  dsimp only [t119073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158428_ok,t158429_ok,t158430_ok]
  decide +kernel
def t119072 : CertTree := (.dual 10002 [(833,p 0x5cb4a04a4e4473143188),(834,p 0x2e52504473143188)] [])
theorem t119072_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,6,10,0,4,5] [] [] t119072 = true := by
  decide +kernel
def t119071 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119071_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,6,10,0,4,5] [11] [] t119071 = true := by
  decide +kernel
def t119070 : CertTree := (.conflictDup 3 5 8 10)
theorem t119070_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,0,11,4,5] [] [] t119070 = true := by
  decide +kernel
def t119069 : CertTree := (.conflictDup 4 6 6 8)
theorem t119069_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,11,0,4,5] [] [] t119069 = true := by
  decide +kernel
def t119068 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t119068_ok : checkTreeNode 12 85 12 [1,2,11,8,7,10,6,0,0,4,5] [] [] t119068 = true := by
  decide +kernel
def t119067 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119067_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,6,0,0,4,5] [11] [] t119067 = true := by
  decide +kernel
def t81222 : CertTree := (.conflictDup 6 8 8 11)
theorem t81222_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,10,7,4,5] [] [] t81222 = true := by
  decide +kernel
def t81221 : CertTree := (.advance 8 10 t119162)
theorem t81221_ok : checkTreeNode 12 85 11 [1,2,0,0,10,8,6,0,7,4,5] [] [] t81221 = true := by
  dsimp only [t81221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119162_ok]
  decide +kernel
def t81220 : CertTree := (.advance 8 10 t119161)
theorem t81220_ok : checkTreeNode 12 85 11 [1,2,0,10,0,8,6,0,7,4,5] [] [] t81220 = true := by
  dsimp only [t81220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119161_ok]
  decide +kernel
def t81219 : CertTree := (.dual 10005 [(541,p 0x2e5a0e2d062278c41842082102),(270,p 0x89083884187922106),(2162,p 0x21081a2108),(2432,p 0x2108)] [])
theorem t81219_ok : checkTreeNode 12 85 11 [1,2,10,0,0,8,6,0,7,4,5] [] [] t81219 = true := by
  decide +kernel
def t81218 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t81218_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,0,7,4,5] [10] [] t81218 = true := by
  decide +kernel
def t81217 : CertTree := (.conflictDup 6 8 8 11)
theorem t81217_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,10,7,4,5] [] [] t81217 = true := by
  decide +kernel
def t81216 : CertTree := (.conflictDup 5 7 8 11)
theorem t81216_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,6,0,7,4,5] [] [] t81216 = true := by
  decide +kernel
def t81215 : CertTree := (.advance 8 10 t119160)
theorem t81215_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,6,0,7,4,5] [] [] t81215 = true := by
  dsimp only [t81215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119160_ok]
  decide +kernel
def t81214 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t81214_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,6,0,7,4,5] [] [] t81214 = true := by
  decide +kernel
def t81213 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t81213_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,0,7,4,5] [10] [] t81213 = true := by
  decide +kernel
def t81212 : CertTree := (.conflictDup 6 8 8 11)
theorem t81212_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,6,10,7,4,5] [] [] t81212 = true := by
  decide +kernel
def t81211 : CertTree := (.conflictDup 5 7 8 11)
theorem t81211_ok : checkTreeNode 12 85 11 [1,2,0,8,0,10,6,0,7,4,5] [] [] t81211 = true := by
  decide +kernel
def t81210 : CertTree := (.advance 8 10 t119159)
theorem t81210_ok : checkTreeNode 12 85 11 [1,2,0,8,10,0,6,0,7,4,5] [] [] t81210 = true := by
  dsimp only [t81210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119159_ok]
  decide +kernel
def t81209 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t81209_ok : checkTreeNode 12 85 11 [1,2,10,8,0,0,6,0,7,4,5] [] [] t81209 = true := by
  decide +kernel
def t81208 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t81208_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,6,0,7,4,5] [10] [] t81208 = true := by
  decide +kernel
def t81207 : CertTree := (.conflictDup 5 7 8 10)
theorem t81207_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,7,10,4,5] [] [] t81207 = true := by
  decide +kernel
def t81206 : CertTree := (.branch false t119155 [(2,t119156),(3,t119157),(8,t119158)])
theorem t81206_ok : checkTreeNode 12 85 11 [1,2,0,0,10,8,6,7,0,4,5] [] [] t81206 = true := by
  dsimp only [t81206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119155_ok,t119156_ok,t119157_ok,t119158_ok]
  decide +kernel
def t81205 : CertTree := (.branch false t119151 [(2,t119152),(4,t119153),(8,t119154)])
theorem t81205_ok : checkTreeNode 12 85 11 [1,2,0,10,0,8,6,7,0,4,5] [] [] t81205 = true := by
  dsimp only [t81205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119151_ok,t119152_ok,t119153_ok,t119154_ok]
  decide +kernel
def t81204 : CertTree := (.conflictDup 0 3 6 8)
theorem t81204_ok : checkTreeNode 12 85 11 [1,2,10,0,0,8,6,7,0,4,5] [] [] t81204 = true := by
  decide +kernel
def t81203 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t81203_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,7,0,4,5] [10] [] t81203 = true := by
  decide +kernel
def t81202 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t81202_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,7,10,4,5] [] [] t81202 = true := by
  decide +kernel
def t81201 : CertTree := (.branch false t119147 [(2,t119148),(3,t119149),(8,t119150)])
theorem t81201_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,6,7,0,4,5] [] [] t81201 = true := by
  dsimp only [t81201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119147_ok,t119148_ok,t119149_ok,t119150_ok]
  decide +kernel
def t81200 : CertTree := (.branch false t119143 [(2,t119144),(5,t119145),(8,t119146)])
theorem t81200_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,6,7,0,4,5] [] [] t81200 = true := by
  dsimp only [t81200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119143_ok,t119144_ok,t119145_ok,t119146_ok]
  decide +kernel
def t81199 : CertTree := (.conflictDup 0 3 6 8)
theorem t81199_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,6,7,0,4,5] [] [] t81199 = true := by
  decide +kernel
def t81198 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81198_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,7,0,4,5] [10] [] t81198 = true := by
  decide +kernel
def t81197 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t81197_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,6,7,10,4,5] [] [] t81197 = true := by
  decide +kernel
def t81196 : CertTree := (.branch false t119139 [(2,t119140),(4,t119141),(8,t119142)])
theorem t81196_ok : checkTreeNode 12 85 11 [1,2,0,8,0,10,6,7,0,4,5] [] [] t81196 = true := by
  dsimp only [t81196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119139_ok,t119140_ok,t119141_ok,t119142_ok]
  decide +kernel
def t81195 : CertTree := (.branch false t119135 [(2,t119136),(5,t119137),(8,t119138)])
theorem t81195_ok : checkTreeNode 12 85 11 [1,2,0,8,10,0,6,7,0,4,5] [] [] t81195 = true := by
  dsimp only [t81195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119135_ok,t119136_ok,t119137_ok,t119138_ok]
  decide +kernel
def t81194 : CertTree := (.conflictDup 0 3 6 8)
theorem t81194_ok : checkTreeNode 12 85 11 [1,2,10,8,0,0,6,7,0,4,5] [] [] t81194 = true := by
  decide +kernel
def t81193 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81193_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,6,7,0,4,5] [10] [] t81193 = true := by
  decide +kernel
def t81192 : CertTree := (.dual 10002 [(909,p 0x44d2c518820c2),(455,p 0x44d24418820c2)] [])
theorem t81192_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,6,10,8,4,5] [] [] t81192 = true := by
  decide +kernel
def t81191 : CertTree := (.conflictDup 4 6 8 11)
theorem t81191_ok : checkTreeNode 12 85 11 [1,2,0,0,10,7,6,0,8,4,5] [] [] t81191 = true := by
  decide +kernel
def t81190 : CertTree := (.branch false t119131 [(2,t119132),(4,t119133),(7,t119134)])
theorem t81190_ok : checkTreeNode 12 85 11 [1,2,0,10,0,7,6,0,8,4,5] [] [] t81190 = true := by
  dsimp only [t81190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119131_ok,t119132_ok,t119133_ok,t119134_ok]
  decide +kernel
def t81189 : CertTree := (.conflictDup 1 3 8 10)
theorem t81189_ok : checkTreeNode 12 85 11 [1,2,10,0,0,7,6,0,8,4,5] [] [] t81189 = true := by
  decide +kernel
def t81188 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t81188_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,6,0,8,4,5] [10] [] t81188 = true := by
  decide +kernel
def t81187 : CertTree := (.conflictDup 6 8 8 10)
theorem t81187_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,6,8,10,4,5] [] [] t81187 = true := by
  decide +kernel
def t81186 : CertTree := (.branch false t119127 [(2,t119128),(3,t119129),(8,t119130)])
theorem t81186_ok : checkTreeNode 12 85 11 [1,2,0,0,10,7,6,8,0,4,5] [] [] t81186 = true := by
  dsimp only [t81186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119127_ok,t119128_ok,t119129_ok,t119130_ok]
  decide +kernel
def t81185 : CertTree := (.branch false t119123 [(2,t119124),(4,t119125),(8,t119126)])
theorem t81185_ok : checkTreeNode 12 85 11 [1,2,0,10,0,7,6,8,0,4,5] [] [] t81185 = true := by
  dsimp only [t81185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119123_ok,t119124_ok,t119125_ok,t119126_ok]
  decide +kernel
def t81184 : CertTree := (.conflictDup 0 3 5 7)
theorem t81184_ok : checkTreeNode 12 85 11 [1,2,10,0,0,7,6,8,0,4,5] [] [] t81184 = true := by
  decide +kernel
def t81183 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t81183_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,6,8,0,4,5] [10] [] t81183 = true := by
  decide +kernel
def t81182 : CertTree := (.branch false t119119 [(2,t119120),(3,t119121),(7,t119122)])
theorem t81182_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,6,0,10,4,5] [] [] t81182 = true := by
  dsimp only [t81182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119119_ok,t119120_ok,t119121_ok,t119122_ok]
  decide +kernel
def t81181 : CertTree := (.branch false t119115 [(2,t119116),(3,t119117),(8,t119118)])
theorem t81181_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,6,10,0,4,5] [] [] t81181 = true := by
  dsimp only [t81181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119115_ok,t119116_ok,t119117_ok,t119118_ok]
  decide +kernel
def t81180 : CertTree := (.branch false t119111 [(2,t119112),(7,t119113),(8,t119114)])
theorem t81180_ok : checkTreeNode 12 85 11 [1,2,0,10,8,7,6,0,0,4,5] [] [] t81180 = true := by
  dsimp only [t81180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119111_ok,t119112_ok,t119113_ok,t119114_ok]
  decide +kernel
def t81179 : CertTree := (.conflictDup 0 3 5 7)
theorem t81179_ok : checkTreeNode 12 85 11 [1,2,10,0,8,7,6,0,0,4,5] [] [] t81179 = true := by
  decide +kernel
def t81178 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t81178_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,6,0,0,4,5] [10] [] t81178 = true := by
  decide +kernel
def t81177 : CertTree := (.branch false t119107 [(2,t119108),(4,t119109),(7,t119110)])
theorem t81177_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,6,0,10,4,5] [] [] t81177 = true := by
  dsimp only [t81177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119107_ok,t119108_ok,t119109_ok,t119110_ok]
  decide +kernel
def t81176 : CertTree := (.branch false t119103 [(2,t119104),(4,t119105),(8,t119106)])
theorem t81176_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,6,10,0,4,5] [] [] t81176 = true := by
  dsimp only [t81176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119103_ok,t119104_ok,t119105_ok,t119106_ok]
  decide +kernel
def t81175 : CertTree := (.branch false t119099 [(2,t119100),(7,t119101),(8,t119102)])
theorem t81175_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,6,0,0,4,5] [] [] t81175 = true := by
  dsimp only [t81175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119099_ok,t119100_ok,t119101_ok,t119102_ok]
  decide +kernel
def t81174 : CertTree := (.conflictDup 0 3 5 7)
theorem t81174_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,6,0,0,4,5] [] [] t81174 = true := by
  decide +kernel
def t81173 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81173_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,6,0,0,4,5] [10] [] t81173 = true := by
  decide +kernel
def t81172 : CertTree := (.branch false t119095 [(2,t119096),(3,t119097),(5,t119098)])
theorem t81172_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,6,10,8,4,5] [] [] t81172 = true := by
  dsimp only [t81172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119095_ok,t119096_ok,t119097_ok,t119098_ok]
  decide +kernel
def t81171 : CertTree := (.conflictDup 4 6 8 11)
theorem t81171_ok : checkTreeNode 12 85 11 [1,2,0,0,7,10,6,0,8,4,5] [] [] t81171 = true := by
  decide +kernel
def t81170 : CertTree := (.conflictDup 3 5 8 11)
theorem t81170_ok : checkTreeNode 12 85 11 [1,2,0,10,7,0,6,0,8,4,5] [] [] t81170 = true := by
  decide +kernel
def t81169 : CertTree := (.conflictDup 1 3 8 10)
theorem t81169_ok : checkTreeNode 12 85 11 [1,2,10,0,7,0,6,0,8,4,5] [] [] t81169 = true := by
  decide +kernel
def t81168 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t81168_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,6,0,8,4,5] [10] [] t81168 = true := by
  decide +kernel
def t81167 : CertTree := (.conflictDup 6 8 8 10)
theorem t81167_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,6,8,10,4,5] [] [] t81167 = true := by
  decide +kernel
def t81166 : CertTree := (.branch false t119091 [(2,t119092),(3,t119093),(8,t119094)])
theorem t81166_ok : checkTreeNode 12 85 11 [1,2,0,0,7,10,6,8,0,4,5] [] [] t81166 = true := by
  dsimp only [t81166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119091_ok,t119092_ok,t119093_ok,t119094_ok]
  decide +kernel
def t81165 : CertTree := (.branch false t119087 [(2,t119088),(5,t119089),(8,t119090)])
theorem t81165_ok : checkTreeNode 12 85 11 [1,2,0,10,7,0,6,8,0,4,5] [] [] t81165 = true := by
  dsimp only [t81165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119087_ok,t119088_ok,t119089_ok,t119090_ok]
  decide +kernel
def t81164 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t81164_ok : checkTreeNode 12 85 11 [1,2,10,0,7,0,6,8,0,4,5] [] [] t81164 = true := by
  decide +kernel
def t81163 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81163_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,6,8,0,4,5] [10] [] t81163 = true := by
  decide +kernel
def t81162 : CertTree := (.conflictDup 5 7 8 10)
theorem t81162_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,6,0,10,4,5] [] [] t81162 = true := by
  decide +kernel
def t81161 : CertTree := (.branch false t119083 [(2,t119084),(3,t119085),(8,t119086)])
theorem t81161_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,6,10,0,4,5] [] [] t81161 = true := by
  dsimp only [t81161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119083_ok,t119084_ok,t119085_ok,t119086_ok]
  decide +kernel
def t81160 : CertTree := (.branch false t119079 [(2,t119080),(7,t119081),(8,t119082)])
theorem t81160_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,6,0,0,4,5] [] [] t81160 = true := by
  dsimp only [t81160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119079_ok,t119080_ok,t119081_ok,t119082_ok]
  decide +kernel
def t81159 : CertTree := (.dual 10000 [(3333,p 0x5484202108),(3334,p 0x4c84202108),(3333,p 0x84202108)] [])
theorem t81159_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,6,0,0,4,5] [] [] t81159 = true := by
  decide +kernel
def t81158 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t81158_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,6,0,0,4,5] [10] [] t81158 = true := by
  decide +kernel
def t81157 : CertTree := (.branch false t119075 [(2,t119076),(5,t119077),(7,t119078)])
theorem t81157_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,0,10,4,5] [] [] t81157 = true := by
  dsimp only [t81157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119075_ok,t119076_ok,t119077_ok,t119078_ok]
  decide +kernel
def t81156 : CertTree := (.branch false t119071 [(2,t119072),(5,t119073),(8,t119074)])
theorem t81156_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,10,0,4,5] [] [] t81156 = true := by
  dsimp only [t81156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119071_ok,t119072_ok,t119073_ok,t119074_ok]
  decide +kernel
def t81155 : CertTree := (.branch false t119067 [(2,t119068),(7,t119069),(8,t119070)])
theorem t81155_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,6,0,0,4,5] [] [] t81155 = true := by
  dsimp only [t81155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119067_ok,t119068_ok,t119069_ok,t119070_ok]
  decide +kernel
def t81154 : CertTree := (.dual 10001 [(241,p 0x175c941c88e62873103986),(964,p 0xbae4a0e4473143188),(60,p 0xbaa4a0e4473143188),(181,p 0xba6420e4473143188),(120,p 0x5d121071e318a),(121,p 0x1344841c398c)] [])
theorem t81154_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,6,0,0,4,5] [] [] t81154 = true := by
  decide +kernel
def t81153 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81153_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,6,0,0,4,5] [10] [] t81153 = true := by
  decide +kernel
def t45440 : CertTree := (.branch false t81218 [(2,t81219),(3,t81220),(4,t81221),(7,t81222)])
theorem t45440_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,0,7,4,5] [] [] t45440 = true := by
  dsimp only [t45440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81218_ok,t81219_ok,t81220_ok,t81221_ok,t81222_ok]
  decide +kernel
def t45439 : CertTree := (.branch false t81213 [(2,t81214),(3,t81215),(5,t81216),(7,t81217)])
theorem t45439_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,0,7,4,5] [] [] t45439 = true := by
  dsimp only [t45439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81213_ok,t81214_ok,t81215_ok,t81216_ok,t81217_ok]
  decide +kernel
def t45438 : CertTree := (.branch false t81208 [(2,t81209),(4,t81210),(5,t81211),(7,t81212)])
theorem t45438_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,0,7,4,5] [] [] t45438 = true := by
  dsimp only [t45438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81208_ok,t81209_ok,t81210_ok,t81211_ok,t81212_ok]
  decide +kernel
def t45437 : CertTree := (.branch false t81203 [(2,t81204),(3,t81205),(4,t81206),(8,t81207)])
theorem t45437_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,7,0,4,5] [] [] t45437 = true := by
  dsimp only [t45437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81203_ok,t81204_ok,t81205_ok,t81206_ok,t81207_ok]
  decide +kernel
def t45436 : CertTree := (.branch false t81198 [(2,t81199),(3,t81200),(5,t81201),(8,t81202)])
theorem t45436_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,7,0,4,5] [] [] t45436 = true := by
  dsimp only [t45436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81198_ok,t81199_ok,t81200_ok,t81201_ok,t81202_ok]
  decide +kernel
def t45435 : CertTree := (.branch false t81193 [(2,t81194),(4,t81195),(5,t81196),(8,t81197)])
theorem t45435_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,7,0,4,5] [] [] t45435 = true := by
  dsimp only [t45435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81193_ok,t81194_ok,t81195_ok,t81196_ok,t81197_ok]
  decide +kernel
def t45434 : CertTree := (.branch false t81188 [(2,t81189),(3,t81190),(4,t81191),(7,t81192)])
theorem t45434_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,6,0,8,4,5] [] [] t45434 = true := by
  dsimp only [t45434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81188_ok,t81189_ok,t81190_ok,t81191_ok,t81192_ok]
  decide +kernel
def t45433 : CertTree := (.branch false t81183 [(2,t81184),(3,t81185),(4,t81186),(8,t81187)])
theorem t45433_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,6,8,0,4,5] [] [] t45433 = true := by
  dsimp only [t45433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81183_ok,t81184_ok,t81185_ok,t81186_ok,t81187_ok]
  decide +kernel
def t45432 : CertTree := (.branch false t81178 [(2,t81179),(3,t81180),(7,t81181),(8,t81182)])
theorem t45432_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,6,0,0,4,5] [] [] t45432 = true := by
  dsimp only [t45432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81178_ok,t81179_ok,t81180_ok,t81181_ok,t81182_ok]
  decide +kernel
def t45431 : CertTree := (.branch false t81173 [(2,t81174),(4,t81175),(7,t81176),(8,t81177)])
theorem t45431_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,0,0,4,5] [] [] t45431 = true := by
  dsimp only [t45431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81173_ok,t81174_ok,t81175_ok,t81176_ok,t81177_ok]
  decide +kernel
def t45430 : CertTree := (.branch false t81168 [(2,t81169),(3,t81170),(5,t81171),(7,t81172)])
theorem t45430_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,0,8,4,5] [] [] t45430 = true := by
  dsimp only [t45430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81168_ok,t81169_ok,t81170_ok,t81171_ok,t81172_ok]
  decide +kernel
def t45429 : CertTree := (.branch false t81163 [(2,t81164),(3,t81165),(5,t81166),(8,t81167)])
theorem t45429_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,6,8,0,4,5] [] [] t45429 = true := by
  dsimp only [t45429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81163_ok,t81164_ok,t81165_ok,t81166_ok,t81167_ok]
  decide +kernel
def t45428 : CertTree := (.branch false t81158 [(2,t81159),(3,t81160),(7,t81161),(8,t81162)])
theorem t45428_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,6,0,0,4,5] [] [] t45428 = true := by
  dsimp only [t45428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81158_ok,t81159_ok,t81160_ok,t81161_ok,t81162_ok]
  decide +kernel
def t45427 : CertTree := (.branch false t81153 [(2,t81154),(5,t81155),(7,t81156),(8,t81157)])
theorem t45427_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,6,0,0,4,5] [] [] t45427 = true := by
  dsimp only [t45427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81153_ok,t81154_ok,t81155_ok,t81156_ok,t81157_ok]
  decide +kernel
def t23120 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t23120_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,8,7,4,5] [] [] t23120 = true := by
  decide +kernel
def t23119 : CertTree := (.advance 9 11 t45440)
theorem t23119_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,0,7,4,5] [] [] t23119 = true := by
  dsimp only [t23119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45440_ok]
  decide +kernel
def t23118 : CertTree := (.advance 9 11 t45439)
theorem t23118_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,0,7,4,5] [] [] t23118 = true := by
  dsimp only [t23118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45439_ok]
  decide +kernel
def t23117 : CertTree := (.advance 9 11 t45438)
theorem t23117_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,0,7,4,5] [] [] t23117 = true := by
  dsimp only [t23117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45438_ok]
  decide +kernel
def t23116 : CertTree := (.conflictDup 0 3 8 10)
theorem t23116_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,0,7,4,5] [] [] t23116 = true := by
  decide +kernel
def t23115 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t23115_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,0,7,4,5] [8] [] t23115 = true := by
  decide +kernel
def t23114 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t23114_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,7,8,4,5] [] [] t23114 = true := by
  decide +kernel
def t23113 : CertTree := (.advance 9 11 t45437)
theorem t23113_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,7,0,4,5] [] [] t23113 = true := by
  dsimp only [t23113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45437_ok]
  decide +kernel
def t23112 : CertTree := (.advance 9 11 t45436)
theorem t23112_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,7,0,4,5] [] [] t23112 = true := by
  dsimp only [t23112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45436_ok]
  decide +kernel
def t23111 : CertTree := (.advance 9 11 t45435)
theorem t23111_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,7,0,4,5] [] [] t23111 = true := by
  dsimp only [t23111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45435_ok]
  decide +kernel
def t23110 : CertTree := (.dual 4 [(1,p 0x5c94a06962108),(3,p 0x6962108)] [])
theorem t23110_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,7,0,4,5] [] [] t23110 = true := by
  decide +kernel
def t23109 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t23109_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,7,0,4,5] [8] [] t23109 = true := by
  decide +kernel
def t23108 : CertTree := (.advance 9 11 t45434)
theorem t23108_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,0,8,4,5] [] [] t23108 = true := by
  dsimp only [t23108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45434_ok]
  decide +kernel
def t23107 : CertTree := (.advance 9 11 t45433)
theorem t23107_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,8,0,4,5] [] [] t23107 = true := by
  dsimp only [t23107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45433_ok]
  decide +kernel
def t23106 : CertTree := (.advance 9 11 t45432)
theorem t23106_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,6,0,0,4,5] [] [] t23106 = true := by
  dsimp only [t23106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45432_ok]
  decide +kernel
def t23105 : CertTree := (.advance 9 11 t45431)
theorem t23105_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,6,0,0,4,5] [] [] t23105 = true := by
  dsimp only [t23105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45431_ok]
  decide +kernel
def t23104 : CertTree := (.dual 10000 [(909,p 0x5d321071a2908),(909,p 0x5d121071a2108),(1818,p 0x152108162108),(3637,p 0x2108162108),(1818,p 0x2108)] [])
theorem t23104_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,6,0,0,4,5] [] [] t23104 = true := by
  decide +kernel
def t23103 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t23103_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,0,0,4,5] [8] [] t23103 = true := by
  decide +kernel
def t23102 : CertTree := (.advance 9 11 t45430)
theorem t23102_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,0,8,4,5] [] [] t23102 = true := by
  dsimp only [t23102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45430_ok]
  decide +kernel
def t23101 : CertTree := (.advance 9 11 t45429)
theorem t23101_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,8,0,4,5] [] [] t23101 = true := by
  dsimp only [t23101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45429_ok]
  decide +kernel
def t23100 : CertTree := (.advance 9 11 t45428)
theorem t23100_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,6,0,0,4,5] [] [] t23100 = true := by
  dsimp only [t23100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45428_ok]
  decide +kernel
def t23099 : CertTree := (.advance 9 11 t45427)
theorem t23099_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,6,0,0,4,5] [] [] t23099 = true := by
  dsimp only [t23099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45427_ok]
  decide +kernel
def t23098 : CertTree := (.dual 2 [(1,p 0xa9084063182108),(1,p 0x1084063182108)] [])
theorem t23098_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,6,0,0,4,5] [] [] t23098 = true := by
  decide +kernel
def t23097 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t23097_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,6,0,0,4,5] [8] [] t23097 = true := by
  decide +kernel
def t11198 : CertTree := (.conflictDup 1 3 9 11)
theorem t11198_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,6,0,4,5] [] [] t11198 = true := by
  decide +kernel
def t11197 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t11197_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,6,0,4,5] [7] [] t11197 = true := by
  decide +kernel
def t11196 : CertTree := (.branch false t23115 [(2,t23116),(3,t23117),(4,t23118),(5,t23119),(7,t23120)])
theorem t11196_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,7,4,5] [] [] t11196 = true := by
  dsimp only [t11196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23115_ok,t23116_ok,t23117_ok,t23118_ok,t23119_ok,t23120_ok]
  decide +kernel
def t11195 : CertTree := (.branch false t23109 [(2,t23110),(3,t23111),(4,t23112),(5,t23113),(8,t23114)])
theorem t11195_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,7,0,4,5] [] [] t11195 = true := by
  dsimp only [t11195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23109_ok,t23110_ok,t23111_ok,t23112_ok,t23113_ok,t23114_ok]
  decide +kernel
def t11194 : CertTree := (.branch false t23103 [(2,t23104),(3,t23105),(4,t23106),(7,t23107),(8,t23108)])
theorem t11194_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,6,0,0,4,5] [] [] t11194 = true := by
  dsimp only [t11194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23103_ok,t23104_ok,t23105_ok,t23106_ok,t23107_ok,t23108_ok]
  decide +kernel
def t11193 : CertTree := (.branch false t23097 [(2,t23098),(3,t23099),(5,t23100),(7,t23101),(8,t23102)])
theorem t11193_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,6,0,0,4,5] [] [] t11193 = true := by
  dsimp only [t11193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23097_ok,t23098_ok,t23099_ok,t23100_ok,t23101_ok,t23102_ok]
  decide +kernel
end Pure12L85
