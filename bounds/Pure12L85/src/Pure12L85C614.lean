import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206623 : CertTree := (.conflictDup 3 6 8 11)
theorem t206623_ok : checkTreeNode 12 85 15 [1,7,0,6,4,9,12,11,14,3,2] [] [] t206623 = true := by
  decide +kernel
def t206622 : CertTree := (.conflictDup 0 5 5 8)
theorem t206622_ok : checkTreeNode 12 85 15 [1,7,14,6,4,9,12,11,0,3,2] [] [] t206622 = true := by
  decide +kernel
def t206621 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206621_ok : checkTreeNode 12 85 15 [1,7,0,6,4,9,12,11,0,3,2] [14] [] t206621 = true := by
  decide +kernel
def t206620 : CertTree := (.conflictDup 3 6 8 11)
theorem t206620_ok : checkTreeNode 12 85 15 [1,7,0,6,4,9,11,12,14,3,2] [] [] t206620 = true := by
  decide +kernel
def t206619 : CertTree := (.conflictDup 0 5 5 8)
theorem t206619_ok : checkTreeNode 12 85 15 [1,7,14,6,4,9,11,12,0,3,2] [] [] t206619 = true := by
  decide +kernel
def t206618 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206618_ok : checkTreeNode 12 85 15 [1,7,0,6,4,9,11,12,0,3,2] [14] [] t206618 = true := by
  decide +kernel
def t197467 : CertTree := (.conflictDup 3 6 7 11)
theorem t197467_ok : checkTreeNode 12 85 14 [1,8,0,6,4,13,12,7,11,3,2] [] [] t197467 = true := by
  decide +kernel
def t197466 : CertTree := (.conflictDup 2 5 7 11)
theorem t197466_ok : checkTreeNode 12 85 14 [1,8,13,6,4,0,12,7,11,3,2] [] [] t197466 = true := by
  decide +kernel
def t197465 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197465_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,12,7,11,3,2] [13] [] t197465 = true := by
  decide +kernel
def t197464 : CertTree := (.conflictDup 4 6 8 11)
theorem t197464_ok : checkTreeNode 12 85 14 [1,8,0,6,4,13,11,7,12,3,2] [] [] t197464 = true := by
  decide +kernel
def t197463 : CertTree := (.conflictDup 0 3 7 10)
theorem t197463_ok : checkTreeNode 12 85 14 [1,8,13,6,4,0,11,7,12,3,2] [] [] t197463 = true := by
  decide +kernel
def t197462 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197462_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,11,7,12,3,2] [13] [] t197462 = true := by
  decide +kernel
def t197461 : CertTree := (.conflictDup 6 8 8 11)
theorem t197461_ok : checkTreeNode 12 85 14 [1,8,0,6,4,12,11,7,13,3,2] [] [] t197461 = true := by
  decide +kernel
def t197460 : CertTree := (.conflictDup 2 5 5 7)
theorem t197460_ok : checkTreeNode 12 85 14 [1,8,13,6,4,12,11,7,0,3,2] [] [] t197460 = true := by
  decide +kernel
def t197459 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197459_ok : checkTreeNode 12 85 14 [1,8,0,6,4,12,11,7,0,3,2] [13] [] t197459 = true := by
  decide +kernel
def t197458 : CertTree := (.conflictDup 5 7 7 10)
theorem t197458_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,12,7,13,3,2] [] [] t197458 = true := by
  decide +kernel
def t197457 : CertTree := (.conflictDup 2 4 6 8)
theorem t197457_ok : checkTreeNode 12 85 14 [1,8,13,6,4,11,12,7,0,3,2] [] [] t197457 = true := by
  decide +kernel
def t197456 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197456_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,12,7,0,3,2] [13] [] t197456 = true := by
  decide +kernel
def t197455 : CertTree := (.conflictDup 3 6 7 9)
theorem t197455_ok : checkTreeNode 12 85 14 [1,8,0,6,4,13,7,12,11,3,2] [] [] t197455 = true := by
  decide +kernel
def t197454 : CertTree := (.conflictDup 0 4 7 11)
theorem t197454_ok : checkTreeNode 12 85 14 [1,8,13,6,4,0,7,12,11,3,2] [] [] t197454 = true := by
  decide +kernel
def t197453 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197453_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,7,12,11,3,2] [13] [] t197453 = true := by
  decide +kernel
def t197452 : CertTree := (.conflictDup 0 4 7 10)
theorem t197452_ok : checkTreeNode 12 85 14 [1,8,12,6,4,0,7,13,11,3,2] [] [] t197452 = true := by
  decide +kernel
def t197451 : CertTree := (.conflictDup 1 3 5 7)
theorem t197451_ok : checkTreeNode 12 85 14 [1,8,12,6,4,13,7,0,11,3,2] [] [] t197451 = true := by
  decide +kernel
def t197450 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t197450_ok : checkTreeNode 12 85 14 [1,8,12,6,4,0,7,0,11,3,2] [13] [] t197450 = true := by
  decide +kernel
def t197449 : CertTree := (.conflictDup 4 6 8 11)
theorem t197449_ok : checkTreeNode 12 85 14 [1,8,0,6,4,13,7,11,12,3,2] [] [] t197449 = true := by
  decide +kernel
def t197448 : CertTree := (.conflictDup 0 4 7 11)
theorem t197448_ok : checkTreeNode 12 85 14 [1,8,13,6,4,0,7,11,12,3,2] [] [] t197448 = true := by
  decide +kernel
def t197447 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197447_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,7,11,12,3,2] [13] [] t197447 = true := by
  decide +kernel
def t197446 : CertTree := (.conflictDup 6 8 8 11)
theorem t197446_ok : checkTreeNode 12 85 14 [1,8,0,6,4,12,7,11,13,3,2] [] [] t197446 = true := by
  decide +kernel
def t197445 : CertTree := (.conflictDup 2 4 5 7)
theorem t197445_ok : checkTreeNode 12 85 14 [1,8,13,6,4,12,7,11,0,3,2] [] [] t197445 = true := by
  decide +kernel
def t197444 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197444_ok : checkTreeNode 12 85 14 [1,8,0,6,4,12,7,11,0,3,2] [13] [] t197444 = true := by
  decide +kernel
def t197443 : CertTree := (.conflictDup 5 7 8 11)
theorem t197443_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,7,12,13,3,2] [] [] t197443 = true := by
  decide +kernel
def t197442 : CertTree := (.conflictDup 2 4 6 8)
theorem t197442_ok : checkTreeNode 12 85 14 [1,8,13,6,4,11,7,12,0,3,2] [] [] t197442 = true := by
  decide +kernel
def t197441 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197441_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,7,12,0,3,2] [13] [] t197441 = true := by
  decide +kernel
def t197440 : CertTree := (.conflictDup 5 7 7 11)
theorem t197440_ok : checkTreeNode 12 85 14 [1,7,0,6,4,13,12,9,11,3,2] [] [] t197440 = true := by
  decide +kernel
def t197439 : CertTree := (.conflictDup 2 5 7 10)
theorem t197439_ok : checkTreeNode 12 85 14 [1,7,13,6,4,0,12,9,11,3,2] [] [] t197439 = true := by
  decide +kernel
def t197438 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197438_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,12,9,11,3,2] [13] [] t197438 = true := by
  decide +kernel
def t197437 : CertTree := (.conflictDup 4 6 8 11)
theorem t197437_ok : checkTreeNode 12 85 14 [1,7,0,6,4,13,11,9,12,3,2] [] [] t197437 = true := by
  decide +kernel
def t197436 : CertTree := (.conflictDup 1 4 7 11)
theorem t197436_ok : checkTreeNode 12 85 14 [1,7,13,6,4,0,11,9,12,3,2] [] [] t197436 = true := by
  decide +kernel
def t197435 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197435_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,11,9,12,3,2] [13] [] t197435 = true := by
  decide +kernel
def t197434 : CertTree := (.conflictDup 4 6 8 10)
theorem t197434_ok : checkTreeNode 12 85 14 [1,7,0,6,4,12,11,9,13,3,2] [] [] t197434 = true := by
  decide +kernel
def t197433 : CertTree := (.conflictDup 1 3 6 8)
theorem t197433_ok : checkTreeNode 12 85 14 [1,7,13,6,4,12,11,9,0,3,2] [] [] t197433 = true := by
  decide +kernel
def t197432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197432_ok : checkTreeNode 12 85 14 [1,7,0,6,4,12,11,9,0,3,2] [13] [] t197432 = true := by
  decide +kernel
def t197431 : CertTree := (.conflictDup 4 7 7 10)
theorem t197431_ok : checkTreeNode 12 85 14 [1,7,0,6,4,13,9,12,11,3,2] [] [] t197431 = true := by
  decide +kernel
def t197430 : CertTree := (.conflictDup 1 4 7 10)
theorem t197430_ok : checkTreeNode 12 85 14 [1,7,13,6,4,0,9,12,11,3,2] [] [] t197430 = true := by
  decide +kernel
def t197429 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197429_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,9,12,11,3,2] [13] [] t197429 = true := by
  decide +kernel
def t197428 : CertTree := (.conflictDup 1 5 7 11)
theorem t197428_ok : checkTreeNode 12 85 14 [1,7,12,6,4,0,9,13,11,3,2] [] [] t197428 = true := by
  decide +kernel
def t197427 : CertTree := (.conflictDup 2 5 5 7)
theorem t197427_ok : checkTreeNode 12 85 14 [1,7,12,6,4,13,9,0,11,3,2] [] [] t197427 = true := by
  decide +kernel
def t197426 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t197426_ok : checkTreeNode 12 85 14 [1,7,12,6,4,0,9,0,11,3,2] [13] [] t197426 = true := by
  decide +kernel
def t197425 : CertTree := (.conflictDup 4 6 8 11)
theorem t197425_ok : checkTreeNode 12 85 14 [1,7,0,6,4,13,9,11,12,3,2] [] [] t197425 = true := by
  decide +kernel
def t197424 : CertTree := (.conflictDup 1 4 7 10)
theorem t197424_ok : checkTreeNode 12 85 14 [1,7,13,6,4,0,9,11,12,3,2] [] [] t197424 = true := by
  decide +kernel
def t197423 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197423_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,9,11,12,3,2] [13] [] t197423 = true := by
  decide +kernel
def t197422 : CertTree := (.conflictDup 4 6 8 10)
theorem t197422_ok : checkTreeNode 12 85 14 [1,7,0,6,4,12,9,11,13,3,2] [] [] t197422 = true := by
  decide +kernel
def t197421 : CertTree := (.conflictDup 1 3 6 8)
theorem t197421_ok : checkTreeNode 12 85 14 [1,7,13,6,4,12,9,11,0,3,2] [] [] t197421 = true := by
  decide +kernel
def t197420 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197420_ok : checkTreeNode 12 85 14 [1,7,0,6,4,12,9,11,0,3,2] [13] [] t197420 = true := by
  decide +kernel
def t197419 : CertTree := (.branch false t206621 [(2,t206622),(8,t206623)])
theorem t197419_ok : checkTreeNode 12 85 14 [1,7,0,6,4,9,12,11,0,3,2] [] [] t197419 = true := by
  dsimp only [t197419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206621_ok,t206622_ok,t206623_ok]
  decide +kernel
def t197418 : CertTree := (.branch false t206618 [(2,t206619),(8,t206620)])
theorem t197418_ok : checkTreeNode 12 85 14 [1,7,0,6,4,9,11,12,0,3,2] [] [] t197418 = true := by
  dsimp only [t197418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206618_ok,t206619_ok,t206620_ok]
  decide +kernel
def t177748 : CertTree := (.branch false t197465 [(2,t197466),(5,t197467)])
theorem t177748_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,12,7,11,3,2] [] [] t177748 = true := by
  dsimp only [t177748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197465_ok,t197466_ok,t197467_ok]
  decide +kernel
def t177747 : CertTree := (.conflictDup 4 6 8 11)
theorem t177747_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,0,7,11,3,2] [] [] t177747 = true := by
  decide +kernel
def t177746 : CertTree := (.conflictDup 0 3 7 10)
theorem t177746_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,0,7,11,3,2] [] [] t177746 = true := by
  decide +kernel
def t177745 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t177745_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,0,7,11,3,2] [12] [] t177745 = true := by
  decide +kernel
def t177744 : CertTree := (.branch false t197462 [(2,t197463),(5,t197464)])
theorem t177744_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,11,7,12,3,2] [] [] t177744 = true := by
  dsimp only [t177744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197462_ok,t197463_ok,t197464_ok]
  decide +kernel
def t177743 : CertTree := (.branch false t197459 [(2,t197460),(8,t197461)])
theorem t177743_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,11,7,0,3,2] [] [] t177743 = true := by
  dsimp only [t177743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197459_ok,t197460_ok,t197461_ok]
  decide +kernel
def t177742 : CertTree := (.conflictDup 2 4 6 8)
theorem t177742_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,11,7,0,3,2] [] [] t177742 = true := by
  decide +kernel
def t177741 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177741_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,11,7,0,3,2] [12] [] t177741 = true := by
  decide +kernel
def t177740 : CertTree := (.conflictDup 4 6 8 10)
theorem t177740_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,0,7,12,3,2] [] [] t177740 = true := by
  decide +kernel
def t177739 : CertTree := (.branch false t197456 [(2,t197457),(8,t197458)])
theorem t177739_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,12,7,0,3,2] [] [] t177739 = true := by
  dsimp only [t177739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197456_ok,t197457_ok,t197458_ok]
  decide +kernel
def t177738 : CertTree := (.conflictDup 0 3 3 6)
theorem t177738_ok : checkTreeNode 12 85 13 [1,8,12,6,4,11,0,7,0,3,2] [] [] t177738 = true := by
  decide +kernel
def t177737 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177737_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,0,7,0,3,2] [12] [] t177737 = true := by
  decide +kernel
def t177736 : CertTree := (.conflictDup 2 4 8 11)
theorem t177736_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,0,7,12,3,2] [] [] t177736 = true := by
  decide +kernel
def t177735 : CertTree := (.conflictDup 1 3 6 8)
theorem t177735_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,12,7,0,3,2] [] [] t177735 = true := by
  decide +kernel
def t177734 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t177734_ok : checkTreeNode 12 85 13 [1,8,11,6,4,12,0,7,0,3,2] [] [] t177734 = true := by
  decide +kernel
def t177733 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t177733_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,0,7,0,3,2] [12] [] t177733 = true := by
  decide +kernel
def t177732 : CertTree := (.branch false t197453 [(2,t197454),(5,t197455)])
theorem t177732_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,7,12,11,3,2] [] [] t177732 = true := by
  dsimp only [t177732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197453_ok,t197454_ok,t197455_ok]
  decide +kernel
def t177731 : CertTree := (.conflictDup 4 6 8 11)
theorem t177731_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,7,0,11,3,2] [] [] t177731 = true := by
  decide +kernel
def t177730 : CertTree := (.branch false t197450 [(5,t197451),(7,t197452)])
theorem t177730_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,7,0,11,3,2] [] [] t177730 = true := by
  dsimp only [t177730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197450_ok,t197451_ok,t197452_ok]
  decide +kernel
def t177729 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t177729_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,7,0,11,3,2] [12] [] t177729 = true := by
  decide +kernel
def t177728 : CertTree := (.branch false t197447 [(2,t197448),(5,t197449)])
theorem t177728_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,7,11,12,3,2] [] [] t177728 = true := by
  dsimp only [t177728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197447_ok,t197448_ok,t197449_ok]
  decide +kernel
def t177727 : CertTree := (.branch false t197444 [(2,t197445),(8,t197446)])
theorem t177727_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,7,11,0,3,2] [] [] t177727 = true := by
  dsimp only [t177727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197444_ok,t197445_ok,t197446_ok]
  decide +kernel
def t177726 : CertTree := (.conflictDup 2 4 6 8)
theorem t177726_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,7,11,0,3,2] [] [] t177726 = true := by
  decide +kernel
def t177725 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177725_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,7,11,0,3,2] [12] [] t177725 = true := by
  decide +kernel
def t177724 : CertTree := (.conflictDup 4 6 8 10)
theorem t177724_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,7,0,12,3,2] [] [] t177724 = true := by
  decide +kernel
def t177723 : CertTree := (.branch false t197441 [(2,t197442),(8,t197443)])
theorem t177723_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,7,12,0,3,2] [] [] t177723 = true := by
  dsimp only [t177723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197441_ok,t197442_ok,t197443_ok]
  decide +kernel
def t177722 : CertTree := (.conflictDup 2 4 5 7)
theorem t177722_ok : checkTreeNode 12 85 13 [1,8,12,6,4,11,7,0,0,3,2] [] [] t177722 = true := by
  decide +kernel
def t177721 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177721_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,7,0,0,3,2] [12] [] t177721 = true := by
  decide +kernel
def t177720 : CertTree := (.conflictDup 2 4 8 11)
theorem t177720_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,7,0,12,3,2] [] [] t177720 = true := by
  decide +kernel
def t177719 : CertTree := (.conflictDup 1 3 6 8)
theorem t177719_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,7,12,0,3,2] [] [] t177719 = true := by
  decide +kernel
def t177718 : CertTree := (.conflictDup 1 3 5 7)
theorem t177718_ok : checkTreeNode 12 85 13 [1,8,11,6,4,12,7,0,0,3,2] [] [] t177718 = true := by
  decide +kernel
def t177717 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t177717_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,7,0,0,3,2] [12] [] t177717 = true := by
  decide +kernel
def t177716 : CertTree := (.branch false t197438 [(2,t197439),(5,t197440)])
theorem t177716_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,12,9,11,3,2] [] [] t177716 = true := by
  dsimp only [t177716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197438_ok,t197439_ok,t197440_ok]
  decide +kernel
def t177715 : CertTree := (.conflictDup 4 6 8 11)
theorem t177715_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,0,9,11,3,2] [] [] t177715 = true := by
  decide +kernel
def t177714 : CertTree := (.conflictDup 1 4 7 11)
theorem t177714_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,0,9,11,3,2] [] [] t177714 = true := by
  decide +kernel
def t177713 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t177713_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,0,9,11,3,2] [12] [] t177713 = true := by
  decide +kernel
def t177712 : CertTree := (.branch false t197435 [(2,t197436),(5,t197437)])
theorem t177712_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,11,9,12,3,2] [] [] t177712 = true := by
  dsimp only [t177712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197435_ok,t197436_ok,t197437_ok]
  decide +kernel
def t177711 : CertTree := (.branch false t197432 [(2,t197433),(8,t197434)])
theorem t177711_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,11,9,0,3,2] [] [] t177711 = true := by
  dsimp only [t177711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197432_ok,t197433_ok,t197434_ok]
  decide +kernel
def t177710 : CertTree := (.conflictDup 0 3 6 8)
theorem t177710_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,11,9,0,3,2] [] [] t177710 = true := by
  decide +kernel
def t177709 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177709_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,11,9,0,3,2] [12] [] t177709 = true := by
  decide +kernel
def t177708 : CertTree := (.conflictDup 4 6 8 10)
theorem t177708_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,0,9,12,3,2] [] [] t177708 = true := by
  decide +kernel
def t177707 : CertTree := (.conflictDup 3 6 6 8)
theorem t177707_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,12,9,0,3,2] [] [] t177707 = true := by
  decide +kernel
def t177706 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t177706_ok : checkTreeNode 12 85 13 [1,7,12,6,4,11,0,9,0,3,2] [] [] t177706 = true := by
  decide +kernel
def t177705 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177705_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,0,9,0,3,2] [12] [] t177705 = true := by
  decide +kernel
def t177704 : CertTree := (.branch false t197429 [(2,t197430),(5,t197431)])
theorem t177704_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,9,12,11,3,2] [] [] t177704 = true := by
  dsimp only [t177704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197429_ok,t197430_ok,t197431_ok]
  decide +kernel
def t177703 : CertTree := (.conflictDup 4 6 8 11)
theorem t177703_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,9,0,11,3,2] [] [] t177703 = true := by
  decide +kernel
def t177702 : CertTree := (.branch false t197426 [(5,t197427),(7,t197428)])
theorem t177702_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,9,0,11,3,2] [] [] t177702 = true := by
  dsimp only [t177702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197426_ok,t197427_ok,t197428_ok]
  decide +kernel
def t177701 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t177701_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,9,0,11,3,2] [12] [] t177701 = true := by
  decide +kernel
def t177700 : CertTree := (.branch false t197423 [(2,t197424),(5,t197425)])
theorem t177700_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,9,11,12,3,2] [] [] t177700 = true := by
  dsimp only [t177700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197423_ok,t197424_ok,t197425_ok]
  decide +kernel
def t177699 : CertTree := (.branch false t197420 [(2,t197421),(8,t197422)])
theorem t177699_ok : checkTreeNode 12 85 13 [1,7,0,6,4,12,9,11,0,3,2] [] [] t177699 = true := by
  dsimp only [t177699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197420_ok,t197421_ok,t197422_ok]
  decide +kernel
def t177698 : CertTree := (.conflictDup 0 3 6 8)
theorem t177698_ok : checkTreeNode 12 85 13 [1,7,12,6,4,0,9,11,0,3,2] [] [] t177698 = true := by
  decide +kernel
def t177697 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177697_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,9,11,0,3,2] [12] [] t177697 = true := by
  decide +kernel
def t177696 : CertTree := (.conflictDup 4 6 8 10)
theorem t177696_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,9,0,12,3,2] [] [] t177696 = true := by
  decide +kernel
def t177695 : CertTree := (.conflictDup 3 6 6 8)
theorem t177695_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,9,12,0,3,2] [] [] t177695 = true := by
  decide +kernel
def t177694 : CertTree := (.conflictDup 0 3 5 7)
theorem t177694_ok : checkTreeNode 12 85 13 [1,7,12,6,4,11,9,0,0,3,2] [] [] t177694 = true := by
  decide +kernel
def t177693 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177693_ok : checkTreeNode 12 85 13 [1,7,0,6,4,11,9,0,0,3,2] [12] [] t177693 = true := by
  decide +kernel
def t177692 : CertTree := (.conflictDup 2 4 8 11)
theorem t177692_ok : checkTreeNode 12 85 13 [1,7,11,6,4,0,9,0,12,3,2] [] [] t177692 = true := by
  decide +kernel
def t177691 : CertTree := (.conflictDup 2 5 6 8)
theorem t177691_ok : checkTreeNode 12 85 13 [1,7,11,6,4,0,9,12,0,3,2] [] [] t177691 = true := by
  decide +kernel
def t177690 : CertTree := (.conflictDup 2 5 5 7)
theorem t177690_ok : checkTreeNode 12 85 13 [1,7,11,6,4,12,9,0,0,3,2] [] [] t177690 = true := by
  decide +kernel
def t177689 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t177689_ok : checkTreeNode 12 85 13 [1,7,11,6,4,0,9,0,0,3,2] [12] [] t177689 = true := by
  decide +kernel
def t177688 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t177688_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,0,11,12,3,2] [] [] t177688 = true := by
  decide +kernel
def t177687 : CertTree := (.advance 4 6 t197419)
theorem t177687_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,12,11,0,3,2] [] [] t177687 = true := by
  dsimp only [t177687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197419_ok]
  decide +kernel
def t177686 : CertTree := (.conflictDup 1 3 3 6)
theorem t177686_ok : checkTreeNode 12 85 13 [1,7,12,6,4,9,0,11,0,3,2] [] [] t177686 = true := by
  decide +kernel
def t177685 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177685_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,0,11,0,3,2] [12] [] t177685 = true := by
  decide +kernel
def t177684 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t177684_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,11,0,12,3,2] [] [] t177684 = true := by
  decide +kernel
def t177683 : CertTree := (.advance 4 6 t197418)
theorem t177683_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,11,12,0,3,2] [] [] t177683 = true := by
  dsimp only [t177683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197418_ok]
  decide +kernel
def t177682 : CertTree := (.conflictDup 0 3 5 7)
theorem t177682_ok : checkTreeNode 12 85 13 [1,7,12,6,4,9,11,0,0,3,2] [] [] t177682 = true := by
  decide +kernel
def t177681 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177681_ok : checkTreeNode 12 85 13 [1,7,0,6,4,9,11,0,0,3,2] [12] [] t177681 = true := by
  decide +kernel
def t144883 : CertTree := (.branch false t177745 [(2,t177746),(5,t177747),(6,t177748)])
theorem t144883_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,0,7,11,3,2] [] [] t144883 = true := by
  dsimp only [t144883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177745_ok,t177746_ok,t177747_ok,t177748_ok]
  decide +kernel
def t144882 : CertTree := (.branch false t177741 [(2,t177742),(5,t177743),(8,t177744)])
theorem t144882_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,11,7,0,3,2] [] [] t144882 = true := by
  dsimp only [t144882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177741_ok,t177742_ok,t177743_ok,t177744_ok]
  decide +kernel
def t144881 : CertTree := (.branch false t177737 [(2,t177738),(6,t177739),(8,t177740)])
theorem t144881_ok : checkTreeNode 12 85 12 [1,8,0,6,4,11,0,7,0,3,2] [] [] t144881 = true := by
  dsimp only [t144881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177737_ok,t177738_ok,t177739_ok,t177740_ok]
  decide +kernel
def t144880 : CertTree := (.branch false t177733 [(5,t177734),(6,t177735),(8,t177736)])
theorem t144880_ok : checkTreeNode 12 85 12 [1,8,11,6,4,0,0,7,0,3,2] [] [] t144880 = true := by
  dsimp only [t144880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177733_ok,t177734_ok,t177735_ok,t177736_ok]
  decide +kernel
def t144879 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144879_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,0,7,0,3,2] [11] [] t144879 = true := by
  decide +kernel
def t144878 : CertTree := (.branch false t177729 [(2,t177730),(5,t177731),(7,t177732)])
theorem t144878_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,7,0,11,3,2] [] [] t144878 = true := by
  dsimp only [t144878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177729_ok,t177730_ok,t177731_ok,t177732_ok]
  decide +kernel
def t144877 : CertTree := (.branch false t177725 [(2,t177726),(5,t177727),(8,t177728)])
theorem t144877_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,7,11,0,3,2] [] [] t144877 = true := by
  dsimp only [t144877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177725_ok,t177726_ok,t177727_ok,t177728_ok]
  decide +kernel
def t144876 : CertTree := (.branch false t177721 [(2,t177722),(7,t177723),(8,t177724)])
theorem t144876_ok : checkTreeNode 12 85 12 [1,8,0,6,4,11,7,0,0,3,2] [] [] t144876 = true := by
  dsimp only [t144876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177721_ok,t177722_ok,t177723_ok,t177724_ok]
  decide +kernel
def t144875 : CertTree := (.branch false t177717 [(5,t177718),(7,t177719),(8,t177720)])
theorem t144875_ok : checkTreeNode 12 85 12 [1,8,11,6,4,0,7,0,0,3,2] [] [] t144875 = true := by
  dsimp only [t144875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177717_ok,t177718_ok,t177719_ok,t177720_ok]
  decide +kernel
def t144874 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t144874_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,7,0,0,3,2] [11] [] t144874 = true := by
  decide +kernel
def t144873 : CertTree := (.branch false t177713 [(2,t177714),(5,t177715),(6,t177716)])
theorem t144873_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,0,9,11,3,2] [] [] t144873 = true := by
  dsimp only [t144873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177713_ok,t177714_ok,t177715_ok,t177716_ok]
  decide +kernel
def t144872 : CertTree := (.branch false t177709 [(2,t177710),(5,t177711),(8,t177712)])
theorem t144872_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,11,9,0,3,2] [] [] t144872 = true := by
  dsimp only [t144872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177709_ok,t177710_ok,t177711_ok,t177712_ok]
  decide +kernel
def t144871 : CertTree := (.branch false t177705 [(2,t177706),(6,t177707),(8,t177708)])
theorem t144871_ok : checkTreeNode 12 85 12 [1,7,0,6,4,11,0,9,0,3,2] [] [] t144871 = true := by
  dsimp only [t144871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177705_ok,t177706_ok,t177707_ok,t177708_ok]
  decide +kernel
def t144870 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t144870_ok : checkTreeNode 12 85 12 [1,7,11,6,4,0,0,9,0,3,2] [] [] t144870 = true := by
  decide +kernel
def t144869 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144869_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,0,9,0,3,2] [11] [] t144869 = true := by
  decide +kernel
def t144868 : CertTree := (.branch false t177701 [(2,t177702),(5,t177703),(7,t177704)])
theorem t144868_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,9,0,11,3,2] [] [] t144868 = true := by
  dsimp only [t144868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177701_ok,t177702_ok,t177703_ok,t177704_ok]
  decide +kernel
def t144867 : CertTree := (.branch false t177697 [(2,t177698),(5,t177699),(8,t177700)])
theorem t144867_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,9,11,0,3,2] [] [] t144867 = true := by
  dsimp only [t144867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177697_ok,t177698_ok,t177699_ok,t177700_ok]
  decide +kernel
def t144866 : CertTree := (.branch false t177693 [(2,t177694),(7,t177695),(8,t177696)])
theorem t144866_ok : checkTreeNode 12 85 12 [1,7,0,6,4,11,9,0,0,3,2] [] [] t144866 = true := by
  dsimp only [t144866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177693_ok,t177694_ok,t177695_ok,t177696_ok]
  decide +kernel
def t144865 : CertTree := (.branch false t177689 [(5,t177690),(7,t177691),(8,t177692)])
theorem t144865_ok : checkTreeNode 12 85 12 [1,7,11,6,4,0,9,0,0,3,2] [] [] t144865 = true := by
  dsimp only [t144865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177689_ok,t177690_ok,t177691_ok,t177692_ok]
  decide +kernel
def t144864 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t144864_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,9,0,0,3,2] [11] [] t144864 = true := by
  decide +kernel
def t144863 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t144863_ok : checkTreeNode 12 85 12 [1,7,0,6,4,9,0,0,11,3,2] [] [] t144863 = true := by
  decide +kernel
def t144862 : CertTree := (.branch false t177685 [(2,t177686),(6,t177687),(8,t177688)])
theorem t144862_ok : checkTreeNode 12 85 12 [1,7,0,6,4,9,0,11,0,3,2] [] [] t144862 = true := by
  dsimp only [t144862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177685_ok,t177686_ok,t177687_ok,t177688_ok]
  decide +kernel
def t144861 : CertTree := (.branch false t177681 [(2,t177682),(7,t177683),(8,t177684)])
theorem t144861_ok : checkTreeNode 12 85 12 [1,7,0,6,4,9,11,0,0,3,2] [] [] t144861 = true := by
  dsimp only [t144861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177681_ok,t177682_ok,t177683_ok,t177684_ok]
  decide +kernel
def t144860 : CertTree := (.conflictDup 0 3 3 6)
theorem t144860_ok : checkTreeNode 12 85 12 [1,7,11,6,4,9,0,0,0,3,2] [] [] t144860 = true := by
  decide +kernel
def t144859 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t144859_ok : checkTreeNode 12 85 12 [1,7,0,6,4,9,0,0,0,3,2] [11] [] t144859 = true := by
  decide +kernel
def t105654 : CertTree := (.branch false t144879 [(2,t144880),(5,t144881),(6,t144882),(8,t144883)])
theorem t105654_ok : checkTreeNode 12 85 11 [1,8,0,6,4,0,0,7,0,3,2] [] [] t105654 = true := by
  dsimp only [t105654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144879_ok,t144880_ok,t144881_ok,t144882_ok,t144883_ok]
  decide +kernel
def t105653 : CertTree := (.branch false t144874 [(2,t144875),(5,t144876),(7,t144877),(8,t144878)])
theorem t105653_ok : checkTreeNode 12 85 11 [1,8,0,6,4,0,7,0,0,3,2] [] [] t105653 = true := by
  dsimp only [t105653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144874_ok,t144875_ok,t144876_ok,t144877_ok,t144878_ok]
  decide +kernel
def t105652 : CertTree := (.branch false t144869 [(2,t144870),(5,t144871),(6,t144872),(8,t144873)])
theorem t105652_ok : checkTreeNode 12 85 11 [1,7,0,6,4,0,0,9,0,3,2] [] [] t105652 = true := by
  dsimp only [t105652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144869_ok,t144870_ok,t144871_ok,t144872_ok,t144873_ok]
  decide +kernel
def t105651 : CertTree := (.branch false t144864 [(2,t144865),(5,t144866),(7,t144867),(8,t144868)])
theorem t105651_ok : checkTreeNode 12 85 11 [1,7,0,6,4,0,9,0,0,3,2] [] [] t105651 = true := by
  dsimp only [t105651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144864_ok,t144865_ok,t144866_ok,t144867_ok,t144868_ok]
  decide +kernel
def t105650 : CertTree := (.branch false t144859 [(2,t144860),(6,t144861),(7,t144862),(8,t144863)])
theorem t105650_ok : checkTreeNode 12 85 11 [1,7,0,6,4,9,0,0,0,3,2] [] [] t105650 = true := by
  dsimp only [t105650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144859_ok,t144860_ok,t144861_ok,t144862_ok,t144863_ok]
  decide +kernel
def t67781 : CertTree := (.dual 10001 [(1667,p 0x78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t67781_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,8,7,9,3,2] [] [] t67781 = true := by
  decide +kernel
def t67780 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67780_ok : checkTreeNode 12 85 10 [1,0,0,6,4,9,8,7,0,3,2] [] [] t67780 = true := by
  decide +kernel
def t67779 : CertTree := (.conflictDup 2 4 6 8)
theorem t67779_ok : checkTreeNode 12 85 10 [1,0,9,6,4,0,8,7,0,3,2] [] [] t67779 = true := by
  decide +kernel
def t67778 : CertTree := (.conflictDup 0 2 3 5)
theorem t67778_ok : checkTreeNode 12 85 10 [1,9,0,6,4,0,8,7,0,3,2] [] [] t67778 = true := by
  decide +kernel
def t67777 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67777_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,8,7,0,3,2] [9] [] t67777 = true := by
  decide +kernel
def t67776 : CertTree := (.conflictDup 4 6 8 10)
theorem t67776_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,0,7,9,3,2] [] [] t67776 = true := by
  decide +kernel
def t67775 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67775_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,9,7,0,3,2] [] [] t67775 = true := by
  decide +kernel
def t67774 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67774_ok : checkTreeNode 12 85 10 [1,0,9,6,4,8,0,7,0,3,2] [] [] t67774 = true := by
  decide +kernel
def t67773 : CertTree := (.conflictDup 0 2 3 5)
theorem t67773_ok : checkTreeNode 12 85 10 [1,9,0,6,4,8,0,7,0,3,2] [] [] t67773 = true := by
  decide +kernel
def t67772 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67772_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,0,7,0,3,2] [9] [] t67772 = true := by
  decide +kernel
def t67771 : CertTree := (.advance 3 5 t105654)
theorem t67771_ok : checkTreeNode 12 85 10 [1,8,0,6,4,0,0,7,0,3,2] [] [] t67771 = true := by
  dsimp only [t67771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105654_ok]
  decide +kernel
def t67770 : CertTree := (.dual 10001 [(1667,p 0x78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t67770_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,7,9,8,3,2] [] [] t67770 = true := by
  decide +kernel
def t67769 : CertTree := (.conflictDup 4 6 8 11)
theorem t67769_ok : checkTreeNode 12 85 10 [1,0,0,6,4,9,7,0,8,3,2] [] [] t67769 = true := by
  decide +kernel
def t67768 : CertTree := (.dual 9998 [(833,p 0x2e5a0e44831439881cc3162882),(1667,p 0x421018c60a1082)] [])
theorem t67768_ok : checkTreeNode 12 85 10 [1,0,9,6,4,0,7,0,8,3,2] [] [] t67768 = true := by
  decide +kernel
def t67767 : CertTree := (.conflictDup 0 2 3 5)
theorem t67767_ok : checkTreeNode 12 85 10 [1,9,0,6,4,0,7,0,8,3,2] [] [] t67767 = true := by
  decide +kernel
def t67766 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t67766_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,7,0,8,3,2] [9] [] t67766 = true := by
  decide +kernel
def t67765 : CertTree := (.dual 10001 [(1667,p 0x78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t67765_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,7,8,9,3,2] [] [] t67765 = true := by
  decide +kernel
def t67764 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67764_ok : checkTreeNode 12 85 10 [1,0,0,6,4,9,7,8,0,3,2] [] [] t67764 = true := by
  decide +kernel
def t67763 : CertTree := (.conflictDup 2 4 6 8)
theorem t67763_ok : checkTreeNode 12 85 10 [1,0,9,6,4,0,7,8,0,3,2] [] [] t67763 = true := by
  decide +kernel
def t67762 : CertTree := (.conflictDup 0 2 3 5)
theorem t67762_ok : checkTreeNode 12 85 10 [1,9,0,6,4,0,7,8,0,3,2] [] [] t67762 = true := by
  decide +kernel
def t67761 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67761_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,7,8,0,3,2] [9] [] t67761 = true := by
  decide +kernel
def t67760 : CertTree := (.conflictDup 4 6 8 10)
theorem t67760_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,7,0,9,3,2] [] [] t67760 = true := by
  decide +kernel
def t67759 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t67759_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,7,9,0,3,2] [] [] t67759 = true := by
  decide +kernel
def t67758 : CertTree := (.conflictDup 2 4 5 7)
theorem t67758_ok : checkTreeNode 12 85 10 [1,0,9,6,4,8,7,0,0,3,2] [] [] t67758 = true := by
  decide +kernel
def t67757 : CertTree := (.conflictDup 0 2 3 5)
theorem t67757_ok : checkTreeNode 12 85 10 [1,9,0,6,4,8,7,0,0,3,2] [] [] t67757 = true := by
  decide +kernel
def t67756 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67756_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,7,0,0,3,2] [9] [] t67756 = true := by
  decide +kernel
def t67755 : CertTree := (.advance 3 5 t105653)
theorem t67755_ok : checkTreeNode 12 85 10 [1,8,0,6,4,0,7,0,0,3,2] [] [] t67755 = true := by
  dsimp only [t67755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105653_ok]
  decide +kernel
def t67754 : CertTree := (.conflictDup 3 6 7 9)
theorem t67754_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,0,8,9,3,2] [] [] t67754 = true := by
  decide +kernel
def t67753 : CertTree := (.conflictDup 3 6 6 8)
theorem t67753_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,9,8,0,3,2] [] [] t67753 = true := by
  decide +kernel
def t67752 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67752_ok : checkTreeNode 12 85 10 [1,0,9,6,4,7,0,8,0,3,2] [] [] t67752 = true := by
  decide +kernel
def t67751 : CertTree := (.conflictDup 0 2 3 5)
theorem t67751_ok : checkTreeNode 12 85 10 [1,9,0,6,4,7,0,8,0,3,2] [] [] t67751 = true := by
  decide +kernel
def t67750 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67750_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,0,8,0,3,2] [9] [] t67750 = true := by
  decide +kernel
def t67749 : CertTree := (.dual 9998 [(714,p 0xb9683894186922082),(2143,p 0x842048a1082),(714,p 0x21080a1082)] [])
theorem t67749_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,8,0,9,3,2] [] [] t67749 = true := by
  decide +kernel
def t67748 : CertTree := (.conflictDup 3 6 6 8)
theorem t67748_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,8,9,0,3,2] [] [] t67748 = true := by
  decide +kernel
def t67747 : CertTree := (.conflictDup 2 4 5 7)
theorem t67747_ok : checkTreeNode 12 85 10 [1,0,9,6,4,7,8,0,0,3,2] [] [] t67747 = true := by
  decide +kernel
def t67746 : CertTree := (.conflictDup 0 2 3 5)
theorem t67746_ok : checkTreeNode 12 85 10 [1,9,0,6,4,7,8,0,0,3,2] [] [] t67746 = true := by
  decide +kernel
def t67745 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67745_ok : checkTreeNode 12 85 10 [1,0,0,6,4,7,8,0,0,3,2] [9] [] t67745 = true := by
  decide +kernel
def t67744 : CertTree := (.dual 2 [(1,p 0x44f34631418c6),(1,p 0x44739c18c6)] [])
theorem t67744_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,0,0,9,3,2] [] [] t67744 = true := by
  decide +kernel
def t67743 : CertTree := (.advance 3 5 t105652)
theorem t67743_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,0,9,0,3,2] [] [] t67743 = true := by
  dsimp only [t67743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105652_ok]
  decide +kernel
def t67742 : CertTree := (.advance 3 5 t105651)
theorem t67742_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,9,0,0,3,2] [] [] t67742 = true := by
  dsimp only [t67742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105651_ok]
  decide +kernel
def t67741 : CertTree := (.advance 3 5 t105650)
theorem t67741_ok : checkTreeNode 12 85 10 [1,7,0,6,4,9,0,0,0,3,2] [] [] t67741 = true := by
  dsimp only [t67741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105650_ok]
  decide +kernel
def t67740 : CertTree := (.dual 10001 [(241,p 0x2eba688e62873103986),(964,p 0x175d34473143188),(60,p 0x175534473143188),(181,p 0x174d14473143188),(120,p 0xba289e318a),(121,p 0x268a2398c)] [])
theorem t67740_ok : checkTreeNode 12 85 10 [1,7,9,6,4,0,0,0,0,3,2] [] [] t67740 = true := by
  decide +kernel
def t67739 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t67739_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,0,0,0,3,2] [9] [] t67739 = true := by
  decide +kernel
def t36438 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t36438_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,0,7,8,3,2] [] [] t36438 = true := by
  decide +kernel
def t36437 : CertTree := (.branch false t67777 [(1,t67778),(2,t67779),(5,t67780),(8,t67781)])
theorem t36437_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,8,7,0,3,2] [] [] t36437 = true := by
  dsimp only [t36437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67777_ok,t67778_ok,t67779_ok,t67780_ok,t67781_ok]
  decide +kernel
def t36436 : CertTree := (.branch false t67772 [(1,t67773),(2,t67774),(6,t67775),(8,t67776)])
theorem t36436_ok : checkTreeNode 12 85 9 [1,0,0,6,4,8,0,7,0,3,2] [] [] t36436 = true := by
  dsimp only [t36436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67772_ok,t67773_ok,t67774_ok,t67775_ok,t67776_ok]
  decide +kernel
def t36435 : CertTree := (.dual 10001 [(313,p 0xb969417448314398818c3162882),(312,p 0xb969417447314398818c3162882),(312,p 0xb969415447314398818c3162882),(1,p 0xb969411447314398818c3162882),(312,p 0xb969411447314318818c3162882)] [])
theorem t36435_ok : checkTreeNode 12 85 9 [1,0,8,6,4,0,0,7,0,3,2] [] [] t36435 = true := by
  decide +kernel
def t36434 : CertTree := (.advance 0 2 t67771)
theorem t36434_ok : checkTreeNode 12 85 9 [1,8,0,6,4,0,0,7,0,3,2] [] [] t36434 = true := by
  dsimp only [t36434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67771_ok]
  decide +kernel
def t36433 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t36433_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,0,7,0,3,2] [8] [] t36433 = true := by
  decide +kernel
def t36432 : CertTree := (.branch false t67766 [(1,t67767),(2,t67768),(5,t67769),(7,t67770)])
theorem t36432_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,7,0,8,3,2] [] [] t36432 = true := by
  dsimp only [t36432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67766_ok,t67767_ok,t67768_ok,t67769_ok,t67770_ok]
  decide +kernel
def t36431 : CertTree := (.branch false t67761 [(1,t67762),(2,t67763),(5,t67764),(8,t67765)])
theorem t36431_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,7,8,0,3,2] [] [] t36431 = true := by
  dsimp only [t36431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67761_ok,t67762_ok,t67763_ok,t67764_ok,t67765_ok]
  decide +kernel
def t36430 : CertTree := (.branch false t67756 [(1,t67757),(2,t67758),(7,t67759),(8,t67760)])
theorem t36430_ok : checkTreeNode 12 85 9 [1,0,0,6,4,8,7,0,0,3,2] [] [] t36430 = true := by
  dsimp only [t36430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67756_ok,t67757_ok,t67758_ok,t67759_ok,t67760_ok]
  decide +kernel
def t36429 : CertTree := (.dual 16 [(1,p 0xbae5a0e447314398818c3162882),(1,p 0xbae4a0e447314398818c3162882)] [])
theorem t36429_ok : checkTreeNode 12 85 9 [1,0,8,6,4,0,7,0,0,3,2] [] [] t36429 = true := by
  decide +kernel
def t36428 : CertTree := (.advance 0 2 t67755)
theorem t36428_ok : checkTreeNode 12 85 9 [1,8,0,6,4,0,7,0,0,3,2] [] [] t36428 = true := by
  dsimp only [t36428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67755_ok]
  decide +kernel
def t36427 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t36427_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,7,0,0,3,2] [8] [] t36427 = true := by
  decide +kernel
def t36426 : CertTree := (.conflictDup 4 6 8 10)
theorem t36426_ok : checkTreeNode 12 85 9 [1,0,0,6,4,7,0,0,8,3,2] [] [] t36426 = true := by
  decide +kernel
def t36425 : CertTree := (.branch false t67750 [(1,t67751),(2,t67752),(6,t67753),(8,t67754)])
theorem t36425_ok : checkTreeNode 12 85 9 [1,0,0,6,4,7,0,8,0,3,2] [] [] t36425 = true := by
  dsimp only [t36425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67750_ok,t67751_ok,t67752_ok,t67753_ok,t67754_ok]
  decide +kernel
def t36424 : CertTree := (.branch false t67745 [(1,t67746),(2,t67747),(7,t67748),(8,t67749)])
theorem t36424_ok : checkTreeNode 12 85 9 [1,0,0,6,4,7,8,0,0,3,2] [] [] t36424 = true := by
  dsimp only [t36424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67745_ok,t67746_ok,t67747_ok,t67748_ok,t67749_ok]
  decide +kernel
def t36423 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36423_ok : checkTreeNode 12 85 9 [1,0,8,6,4,7,0,0,0,3,2] [] [] t36423 = true := by
  decide +kernel
def t36422 : CertTree := (.dual 1 [(1,p 0x1344739c18c6)] [])
theorem t36422_ok : checkTreeNode 12 85 9 [1,8,0,6,4,7,0,0,0,3,2] [] [] t36422 = true := by
  decide +kernel
def t36421 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t36421_ok : checkTreeNode 12 85 9 [1,0,0,6,4,7,0,0,0,3,2] [8] [] t36421 = true := by
  decide +kernel
def t36420 : CertTree := (.branch false t67739 [(2,t67740),(5,t67741),(6,t67742),(7,t67743),(8,t67744)])
theorem t36420_ok : checkTreeNode 12 85 9 [1,7,0,6,4,0,0,0,0,3,2] [] [] t36420 = true := by
  dsimp only [t36420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67739_ok,t67740_ok,t67741_ok,t67742_ok,t67743_ok,t67744_ok]
  decide +kernel
def t18465 : CertTree := (.conflictDup 3 5 8 10)
theorem t18465_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,0,7,3,2] [] [] t18465 = true := by
  decide +kernel
def t18464 : CertTree := (.branch false t36433 [(1,t36434),(2,t36435),(5,t36436),(6,t36437),(8,t36438)])
theorem t18464_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,7,0,3,2] [] [] t18464 = true := by
  dsimp only [t18464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36433_ok,t36434_ok,t36435_ok,t36436_ok,t36437_ok,t36438_ok]
  decide +kernel
def t18463 : CertTree := (.branch false t36427 [(1,t36428),(2,t36429),(5,t36430),(7,t36431),(8,t36432)])
theorem t18463_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,7,0,0,3,2] [] [] t18463 = true := by
  dsimp only [t18463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36427_ok,t36428_ok,t36429_ok,t36430_ok,t36431_ok,t36432_ok]
  decide +kernel
def t18462 : CertTree := (.branch false t36421 [(1,t36422),(2,t36423),(6,t36424),(7,t36425),(8,t36426)])
theorem t18462_ok : checkTreeNode 12 85 8 [1,0,0,6,4,7,0,0,0,3,2] [] [] t18462 = true := by
  dsimp only [t18462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36421_ok,t36422_ok,t36423_ok,t36424_ok,t36425_ok,t36426_ok]
  decide +kernel
def t18461 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t18461_ok : checkTreeNode 12 85 8 [1,0,7,6,4,0,0,0,0,3,2] [] [] t18461 = true := by
  decide +kernel
def t18460 : CertTree := (.advance 0 2 t36420)
theorem t18460_ok : checkTreeNode 12 85 8 [1,7,0,6,4,0,0,0,0,3,2] [] [] t18460 = true := by
  dsimp only [t18460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36420_ok]
  decide +kernel
def t18459 : CertTree := (.dual 48 [(2,p 0x2ebae99062873106962882),(1,p 0x2eba688e62863105922082),(2,p 0x2eba288e62863104922082),(3,p 0x174513c631438e1882),(1,p 0x44f18c60a1082)] [])
theorem t18459_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,0,0,3,2] [7] [] t18459 = true := by
  decide +kernel
def t8623 : CertTree := (.branch false t18459 [(1,t18460),(2,t18461),(5,t18462),(6,t18463),(7,t18464),(8,t18465)])
theorem t8623_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,0,0,3,2] [] [] t8623 = true := by
  dsimp only [t8623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18459_ok,t18460_ok,t18461_ok,t18462_ok,t18463_ok,t18464_ok,t18465_ok]
  decide +kernel
end Pure12L85
