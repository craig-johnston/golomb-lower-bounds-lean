import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223487 : CertTree := (.conflictDup 3 5 6 8)
theorem t223487_ok : checkTreeNode 11 72 15 [1,4,0,6,11,8,14,3,7,2] [13] [] t223487 = true := by
  decide +kernel
def t223486 : CertTree := (.conflictDup 0 3 4 6)
theorem t223486_ok : checkTreeNode 11 72 15 [1,4,14,6,11,8,0,3,7,2] [13] [] t223486 = true := by
  decide +kernel
def t223485 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223485_ok : checkTreeNode 11 72 15 [1,4,0,6,11,8,0,3,7,2] [14,13] [] t223485 = true := by
  decide +kernel
def t223484 : CertTree := (.conflictDup 3 5 6 9)
theorem t223484_ok : checkTreeNode 11 72 15 [1,4,0,6,14,7,9,3,8,2] [] [] t223484 = true := by
  decide +kernel
def t223483 : CertTree := (.conflictDup 2 4 6 9)
theorem t223483_ok : checkTreeNode 11 72 15 [1,4,14,6,0,7,9,3,8,2] [] [] t223483 = true := by
  decide +kernel
def t223482 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t223482_ok : checkTreeNode 11 72 15 [1,4,0,6,0,7,9,3,8,2] [14] [] t223482 = true := by
  decide +kernel
def t223481 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223481_ok : checkTreeNode 11 72 15 [1,4,0,6,9,7,14,3,8,2] [12] [] t223481 = true := by
  decide +kernel
def t223480 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t223480_ok : checkTreeNode 11 72 15 [1,4,14,6,9,7,0,3,8,2] [12] [] t223480 = true := by
  decide +kernel
def t223479 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223479_ok : checkTreeNode 11 72 15 [1,4,0,6,9,7,0,3,8,2] [14,12] [] t223479 = true := by
  decide +kernel
def t214559 : CertTree := (.conflictDup 3 6 6 10)
theorem t214559_ok : checkTreeNode 11 72 14 [1,4,0,11,6,8,13,3,7,2] [] [] t214559 = true := by
  decide +kernel
def t214558 : CertTree := (.conflictDup 1 3 3 5)
theorem t214558_ok : checkTreeNode 11 72 14 [1,4,13,11,6,8,0,3,7,2] [] [] t214558 = true := by
  decide +kernel
def t214557 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t214557_ok : checkTreeNode 11 72 14 [1,4,0,11,6,8,0,3,7,2] [13] [] t214557 = true := by
  decide +kernel
def t214556 : CertTree := (.conflictDup 3 6 6 10)
theorem t214556_ok : checkTreeNode 11 72 14 [1,4,0,8,6,11,13,3,7,2] [] [] t214556 = true := by
  decide +kernel
def t214555 : CertTree := (.conflictDup 1 3 4 6)
theorem t214555_ok : checkTreeNode 11 72 14 [1,4,13,8,6,11,0,3,7,2] [] [] t214555 = true := by
  decide +kernel
def t214554 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t214554_ok : checkTreeNode 11 72 14 [1,4,0,8,6,11,0,3,7,2] [13] [] t214554 = true := by
  decide +kernel
def t214553 : CertTree := (.conflictDup 4 6 6 9)
theorem t214553_ok : checkTreeNode 11 72 14 [1,4,0,6,13,8,11,3,7,2] [] [] t214553 = true := by
  decide +kernel
def t214552 : CertTree := (.conflictDup 1 4 6 10)
theorem t214552_ok : checkTreeNode 11 72 14 [1,4,13,6,0,8,11,3,7,2] [] [] t214552 = true := by
  decide +kernel
def t214551 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t214551_ok : checkTreeNode 11 72 14 [1,4,0,6,0,8,11,3,7,2] [13] [] t214551 = true := by
  decide +kernel
def t214550 : CertTree := (.conflictDup 3 6 6 10)
theorem t214550_ok : checkTreeNode 11 72 14 [1,4,0,6,11,8,13,3,7,2] [] [] t214550 = true := by
  decide +kernel
def t214549 : CertTree := (.conflictDup 2 4 4 6)
theorem t214549_ok : checkTreeNode 11 72 14 [1,4,13,6,11,8,0,3,7,2] [] [] t214549 = true := by
  decide +kernel
def t214548 : CertTree := (.branch false t223485 [(2,t223486),(6,t223487)])
theorem t214548_ok : checkTreeNode 11 72 14 [1,4,0,6,11,8,0,3,7,2] [13] [] t214548 = true := by
  dsimp only [t214548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223485_ok,t223486_ok,t223487_ok]
  decide +kernel
def t214547 : CertTree := (.conflictDup 0 3 6 8)
theorem t214547_ok : checkTreeNode 11 72 14 [1,4,11,6,0,8,13,3,7,2] [] [] t214547 = true := by
  decide +kernel
def t214546 : CertTree := (.conflictDup 1 4 4 6)
theorem t214546_ok : checkTreeNode 11 72 14 [1,4,11,6,13,8,0,3,7,2] [] [] t214546 = true := by
  decide +kernel
def t214545 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t214545_ok : checkTreeNode 11 72 14 [1,4,11,6,0,8,0,3,7,2] [13] [] t214545 = true := by
  decide +kernel
def t214544 : CertTree := (.conflictDup 3 6 6 10)
theorem t214544_ok : checkTreeNode 11 72 14 [1,4,0,6,8,11,13,3,7,2] [] [] t214544 = true := by
  decide +kernel
def t214543 : CertTree := (.conflictDup 2 4 4 6)
theorem t214543_ok : checkTreeNode 11 72 14 [1,4,13,6,8,11,0,3,7,2] [] [] t214543 = true := by
  decide +kernel
def t214542 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t214542_ok : checkTreeNode 11 72 14 [1,4,0,6,8,11,0,3,7,2] [13] [] t214542 = true := by
  decide +kernel
def t214541 : CertTree := (.conflictDup 4 6 6 10)
theorem t214541_ok : checkTreeNode 11 72 14 [1,4,0,6,13,8,7,3,9,2] [] [] t214541 = true := by
  decide +kernel
def t214540 : CertTree := (.conflictDup 2 4 6 9)
theorem t214540_ok : checkTreeNode 11 72 14 [1,4,13,6,0,8,7,3,9,2] [] [] t214540 = true := by
  decide +kernel
def t214539 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214539_ok : checkTreeNode 11 72 14 [1,4,0,6,0,8,7,3,9,2] [13] [] t214539 = true := by
  decide +kernel
def t214538 : CertTree := (.branch false t223482 [(2,t223483),(4,t223484)])
theorem t214538_ok : checkTreeNode 11 72 14 [1,4,0,6,0,7,9,3,8,2] [] [] t214538 = true := by
  dsimp only [t214538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223482_ok,t223483_ok,t223484_ok]
  decide +kernel
def t214537 : CertTree := (.branch false t223479 [(2,t223480),(6,t223481)])
theorem t214537_ok : checkTreeNode 11 72 14 [1,4,0,6,9,7,0,3,8,2] [12] [] t214537 = true := by
  dsimp only [t214537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223479_ok,t223480_ok,t223481_ok]
  decide +kernel
def t214536 : CertTree := (.conflictDup 4 6 8 10)
theorem t214536_ok : checkTreeNode 11 72 14 [1,4,6,0,8,7,9,3,13,2] [] [] t214536 = true := by
  decide +kernel
def t214535 : CertTree := (.conflictDup 2 4 5 8)
theorem t214535_ok : checkTreeNode 11 72 14 [1,4,6,13,8,7,9,3,0,2] [] [] t214535 = true := by
  decide +kernel
def t214534 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214534_ok : checkTreeNode 11 72 14 [1,4,6,0,8,7,9,3,0,2] [13] [] t214534 = true := by
  decide +kernel
def t214533 : CertTree := (.conflictDup 4 6 8 10)
theorem t214533_ok : checkTreeNode 11 72 14 [1,4,6,0,7,8,9,3,13,2] [] [] t214533 = true := by
  decide +kernel
def t214532 : CertTree := (.conflictDup 3 5 5 8)
theorem t214532_ok : checkTreeNode 11 72 14 [1,4,6,13,7,8,9,3,0,2] [] [] t214532 = true := by
  decide +kernel
def t214531 : CertTree := (.dual 10002 [(1333,p 0xa94940a49c68a41842082102),(334,p 0xa94940a49c2908)] [])
theorem t214531_ok : checkTreeNode 11 72 14 [1,4,6,0,7,8,9,3,0,2] [13] [] t214531 = true := by
  decide +kernel
def t214530 : CertTree := (.conflictDup 3 5 8 10)
theorem t214530_ok : checkTreeNode 11 72 14 [1,4,6,8,7,0,9,3,13,2] [] [] t214530 = true := by
  decide +kernel
def t214529 : CertTree := (.conflictDup 1 5 5 8)
theorem t214529_ok : checkTreeNode 11 72 14 [1,4,6,8,7,13,9,3,0,2] [] [] t214529 = true := by
  decide +kernel
def t214528 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214528_ok : checkTreeNode 11 72 14 [1,4,6,8,7,0,9,3,0,2] [13] [] t214528 = true := by
  decide +kernel
def t196360 : CertTree := (.branch false t214557 [(2,t214558),(6,t214559)])
theorem t196360_ok : checkTreeNode 11 72 13 [1,4,0,11,6,8,0,3,7,2] [] [] t196360 = true := by
  dsimp only [t196360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214557_ok,t214558_ok,t214559_ok]
  decide +kernel
def t196359 : CertTree := (.branch false t214554 [(2,t214555),(6,t214556)])
theorem t196359_ok : checkTreeNode 11 72 13 [1,4,0,8,6,11,0,3,7,2] [] [] t196359 = true := by
  dsimp only [t196359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214554_ok,t214555_ok,t214556_ok]
  decide +kernel
def t196358 : CertTree := (.branch false t214551 [(2,t214552),(4,t214553)])
theorem t196358_ok : checkTreeNode 11 72 13 [1,4,0,6,0,8,11,3,7,2] [] [] t196358 = true := by
  dsimp only [t196358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214551_ok,t214552_ok,t214553_ok]
  decide +kernel
def t196357 : CertTree := (.branch false t214548 [(2,t214549),(6,t214550)])
theorem t196357_ok : checkTreeNode 11 72 13 [1,4,0,6,11,8,0,3,7,2] [] [] t196357 = true := by
  dsimp only [t196357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214548_ok,t214549_ok,t214550_ok]
  decide +kernel
def t196356 : CertTree := (.branch false t214545 [(4,t214546),(6,t214547)])
theorem t196356_ok : checkTreeNode 11 72 13 [1,4,11,6,0,8,0,3,7,2] [] [] t196356 = true := by
  dsimp only [t196356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214545_ok,t214546_ok,t214547_ok]
  decide +kernel
def t196355 : CertTree := (.branch false t214542 [(2,t214543),(6,t214544)])
theorem t196355_ok : checkTreeNode 11 72 13 [1,4,0,6,8,11,0,3,7,2] [] [] t196355 = true := by
  dsimp only [t196355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214542_ok,t214543_ok,t214544_ok]
  decide +kernel
def t196354 : CertTree := (.branch false t214539 [(2,t214540),(4,t214541)])
theorem t196354_ok : checkTreeNode 11 72 13 [1,4,0,6,0,8,7,3,9,2] [] [] t196354 = true := by
  dsimp only [t196354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214539_ok,t214540_ok,t214541_ok]
  decide +kernel
def t196353 : CertTree := (.advance 7 10 t214538)
theorem t196353_ok : checkTreeNode 11 72 13 [1,4,0,6,0,7,9,3,8,2] [] [] t196353 = true := by
  dsimp only [t196353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214538_ok]
  decide +kernel
def t196352 : CertTree := (.conflictDup 3 5 6 8)
theorem t196352_ok : checkTreeNode 11 72 13 [1,4,0,6,9,7,12,3,8,2] [] [] t196352 = true := by
  decide +kernel
def t196351 : CertTree := (.conflictDup 1 3 4 6)
theorem t196351_ok : checkTreeNode 11 72 13 [1,4,12,6,9,7,0,3,8,2] [] [] t196351 = true := by
  decide +kernel
def t196350 : CertTree := (.advance 7 10 t214537)
theorem t196350_ok : checkTreeNode 11 72 13 [1,4,0,6,9,7,0,3,8,2] [12] [] t196350 = true := by
  dsimp only [t196350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214537_ok]
  decide +kernel
def t196349 : CertTree := (.branch false t214534 [(3,t214535),(8,t214536)])
theorem t196349_ok : checkTreeNode 11 72 13 [1,4,6,0,8,7,9,3,0,2] [] [] t196349 = true := by
  dsimp only [t196349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214534_ok,t214535_ok,t214536_ok]
  decide +kernel
def t196348 : CertTree := (.conflictDup 2 4 8 10)
theorem t196348_ok : checkTreeNode 11 72 13 [1,4,6,8,9,7,0,3,12,2] [] [] t196348 = true := by
  decide +kernel
def t196347 : CertTree := (.conflictDup 0 4 5 7)
theorem t196347_ok : checkTreeNode 11 72 13 [1,4,6,8,9,7,12,3,0,2] [] [] t196347 = true := by
  decide +kernel
def t196346 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t196346_ok : checkTreeNode 11 72 13 [1,4,6,8,9,7,0,3,0,2] [12] [] t196346 = true := by
  decide +kernel
def t196345 : CertTree := (.branch false t214531 [(3,t214532),(8,t214533)])
theorem t196345_ok : checkTreeNode 11 72 13 [1,4,6,0,7,8,9,3,0,2] [] [] t196345 = true := by
  dsimp only [t196345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214531_ok,t214532_ok,t214533_ok]
  decide +kernel
def t196344 : CertTree := (.branch false t214528 [(5,t214529),(8,t214530)])
theorem t196344_ok : checkTreeNode 11 72 13 [1,4,6,8,7,0,9,3,0,2] [] [] t196344 = true := by
  dsimp only [t196344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214528_ok,t214529_ok,t214530_ok]
  decide +kernel
def t167872 : CertTree := (.conflictDup 4 6 6 8)
theorem t167872_ok : checkTreeNode 11 72 12 [1,4,0,0,6,8,11,3,7,2] [] [] t167872 = true := by
  decide +kernel
def t167871 : CertTree := (.advance 7 10 t196360)
theorem t167871_ok : checkTreeNode 11 72 12 [1,4,0,11,6,8,0,3,7,2] [] [] t167871 = true := by
  dsimp only [t167871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196360_ok]
  decide +kernel
def t167870 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t167870_ok : checkTreeNode 11 72 12 [1,4,11,0,6,8,0,3,7,2] [] [] t167870 = true := by
  decide +kernel
def t167869 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t167869_ok : checkTreeNode 11 72 12 [1,4,0,0,6,8,0,3,7,2] [11] [] t167869 = true := by
  decide +kernel
def t167868 : CertTree := (.conflictDup 3 5 6 8)
theorem t167868_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,11,3,7,2] [] [] t167868 = true := by
  decide +kernel
def t167867 : CertTree := (.advance 7 10 t196359)
theorem t167867_ok : checkTreeNode 11 72 12 [1,4,0,8,6,11,0,3,7,2] [] [] t167867 = true := by
  dsimp only [t167867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196359_ok]
  decide +kernel
def t167866 : CertTree := (.dual 10000 [(3333,p 0x22318c),(3334,p 0x1e318c)] [])
theorem t167866_ok : checkTreeNode 11 72 12 [1,4,11,8,6,0,0,3,7,2] [] [] t167866 = true := by
  decide +kernel
def t167865 : CertTree := (.dual 10000 [(3333,p 0x22318c1c318818c2),(3334,p 0x1e318c)] [])
theorem t167865_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,0,3,7,2] [11] [] t167865 = true := by
  decide +kernel
def t167864 : CertTree := (.conflictDup 5 7 7 10)
theorem t167864_ok : checkTreeNode 11 72 12 [1,4,0,8,6,9,7,3,11,2] [] [] t167864 = true := by
  decide +kernel
def t167863 : CertTree := (.conflictDup 2 4 5 8)
theorem t167863_ok : checkTreeNode 11 72 12 [1,4,11,8,6,9,7,3,0,2] [] [] t167863 = true := by
  decide +kernel
def t167862 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167862_ok : checkTreeNode 11 72 12 [1,4,0,8,6,9,7,3,0,2] [11] [] t167862 = true := by
  decide +kernel
def t167861 : CertTree := (.conflictDup 0 3 8 10)
theorem t167861_ok : checkTreeNode 11 72 12 [1,4,8,0,6,9,7,3,11,2] [] [] t167861 = true := by
  decide +kernel
def t167860 : CertTree := (.conflictDup 2 4 5 8)
theorem t167860_ok : checkTreeNode 11 72 12 [1,4,8,11,6,9,7,3,0,2] [] [] t167860 = true := by
  decide +kernel
def t167859 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t167859_ok : checkTreeNode 11 72 12 [1,4,8,0,6,9,7,3,0,2] [11] [] t167859 = true := by
  decide +kernel
def t167858 : CertTree := (.conflictDup 0 3 8 10)
theorem t167858_ok : checkTreeNode 11 72 12 [1,4,8,9,6,0,7,3,11,2] [] [] t167858 = true := by
  decide +kernel
def t167857 : CertTree := (.conflictDup 1 4 5 8)
theorem t167857_ok : checkTreeNode 11 72 12 [1,4,8,9,6,11,7,3,0,2] [] [] t167857 = true := by
  decide +kernel
def t167856 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167856_ok : checkTreeNode 11 72 12 [1,4,8,9,6,0,7,3,0,2] [11] [] t167856 = true := by
  decide +kernel
def t167855 : CertTree := (.advance 7 10 t196358)
theorem t167855_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,11,3,7,2] [] [] t167855 = true := by
  dsimp only [t167855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196358_ok]
  decide +kernel
def t167854 : CertTree := (.advance 7 10 t196357)
theorem t167854_ok : checkTreeNode 11 72 12 [1,4,0,6,11,8,0,3,7,2] [] [] t167854 = true := by
  dsimp only [t167854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196357_ok]
  decide +kernel
def t167853 : CertTree := (.advance 7 10 t196356)
theorem t167853_ok : checkTreeNode 11 72 12 [1,4,11,6,0,8,0,3,7,2] [] [] t167853 = true := by
  dsimp only [t167853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196356_ok]
  decide +kernel
def t167852 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t167852_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,0,3,7,2] [11] [] t167852 = true := by
  decide +kernel
def t167851 : CertTree := (.conflictDup 3 5 6 8)
theorem t167851_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,11,3,7,2] [] [] t167851 = true := by
  decide +kernel
def t167850 : CertTree := (.advance 7 10 t196355)
theorem t167850_ok : checkTreeNode 11 72 12 [1,4,0,6,8,11,0,3,7,2] [] [] t167850 = true := by
  dsimp only [t167850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196355_ok]
  decide +kernel
def t167849 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t167849_ok : checkTreeNode 11 72 12 [1,4,11,6,8,0,0,3,7,2] [] [] t167849 = true := by
  decide +kernel
def t167848 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t167848_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,0,3,7,2] [11] [] t167848 = true := by
  decide +kernel
def t167847 : CertTree := (.advance 7 9 t196354)
theorem t167847_ok : checkTreeNode 11 72 12 [1,4,0,6,0,8,7,3,9,2] [] [] t167847 = true := by
  dsimp only [t167847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196354_ok]
  decide +kernel
def t167846 : CertTree := (.conflictDup 5 7 7 10)
theorem t167846_ok : checkTreeNode 11 72 12 [1,4,0,6,8,9,7,3,11,2] [] [] t167846 = true := by
  decide +kernel
def t167845 : CertTree := (.conflictDup 0 3 5 7)
theorem t167845_ok : checkTreeNode 11 72 12 [1,4,11,6,8,9,7,3,0,2] [] [] t167845 = true := by
  decide +kernel
def t167844 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167844_ok : checkTreeNode 11 72 12 [1,4,0,6,8,9,7,3,0,2] [11] [] t167844 = true := by
  decide +kernel
def t167843 : CertTree := (.conflictDup 0 3 8 10)
theorem t167843_ok : checkTreeNode 11 72 12 [1,4,8,6,9,0,7,3,11,2] [] [] t167843 = true := by
  decide +kernel
def t167842 : CertTree := (.conflictDup 1 4 5 7)
theorem t167842_ok : checkTreeNode 11 72 12 [1,4,8,6,9,11,7,3,0,2] [] [] t167842 = true := by
  decide +kernel
def t167841 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167841_ok : checkTreeNode 11 72 12 [1,4,8,6,9,0,7,3,0,2] [11] [] t167841 = true := by
  decide +kernel
def t167840 : CertTree := (.advance 6 8 t196353)
theorem t167840_ok : checkTreeNode 11 72 12 [1,4,0,6,0,7,9,3,8,2] [] [] t167840 = true := by
  dsimp only [t167840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196353_ok]
  decide +kernel
def t167839 : CertTree := (.branch false t196350 [(2,t196351),(6,t196352)])
theorem t167839_ok : checkTreeNode 11 72 12 [1,4,0,6,9,7,0,3,8,2] [] [] t167839 = true := by
  dsimp only [t167839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196350_ok,t196351_ok,t196352_ok]
  decide +kernel
def t167838 : CertTree := (.advance 6 8 t196349)
theorem t167838_ok : checkTreeNode 11 72 12 [1,4,6,0,8,7,9,3,0,2] [] [] t167838 = true := by
  dsimp only [t167838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196349_ok]
  decide +kernel
def t167837 : CertTree := (.branch false t196346 [(6,t196347),(8,t196348)])
theorem t167837_ok : checkTreeNode 11 72 12 [1,4,6,8,9,7,0,3,0,2] [] [] t167837 = true := by
  dsimp only [t167837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196346_ok,t196347_ok,t196348_ok]
  decide +kernel
def t167836 : CertTree := (.advance 6 8 t196345)
theorem t167836_ok : checkTreeNode 11 72 12 [1,4,6,0,7,8,9,3,0,2] [] [] t167836 = true := by
  dsimp only [t167836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196345_ok]
  decide +kernel
def t167835 : CertTree := (.advance 6 8 t196344)
theorem t167835_ok : checkTreeNode 11 72 12 [1,4,6,8,7,0,9,3,0,2] [] [] t167835 = true := by
  dsimp only [t167835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196344_ok]
  decide +kernel
def t131288 : CertTree := (.branch false t167869 [(2,t167870),(3,t167871),(6,t167872)])
theorem t131288_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,0,3,7,2] [] [] t131288 = true := by
  dsimp only [t131288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167869_ok,t167870_ok,t167871_ok,t167872_ok]
  decide +kernel
def t131287 : CertTree := (.branch false t167865 [(2,t167866),(5,t167867),(6,t167868)])
theorem t131287_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,0,3,7,2] [] [] t131287 = true := by
  dsimp only [t131287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167865_ok,t167866_ok,t167867_ok,t167868_ok]
  decide +kernel
def t131286 : CertTree := (.branch false t167862 [(2,t167863),(8,t167864)])
theorem t131286_ok : checkTreeNode 11 72 11 [1,4,0,8,6,9,7,3,0,2] [] [] t131286 = true := by
  dsimp only [t131286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167862_ok,t167863_ok,t167864_ok]
  decide +kernel
def t131285 : CertTree := (.branch false t167859 [(3,t167860),(8,t167861)])
theorem t131285_ok : checkTreeNode 11 72 11 [1,4,8,0,6,9,7,3,0,2] [] [] t131285 = true := by
  dsimp only [t131285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167859_ok,t167860_ok,t167861_ok]
  decide +kernel
def t131284 : CertTree := (.branch false t167856 [(5,t167857),(8,t167858)])
theorem t131284_ok : checkTreeNode 11 72 11 [1,4,8,9,6,0,7,3,0,2] [] [] t131284 = true := by
  dsimp only [t131284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167856_ok,t167857_ok,t167858_ok]
  decide +kernel
def t131283 : CertTree := (.conflictDup 6 8 8 10)
theorem t131283_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,9,3,10,2] [] [] t131283 = true := by
  decide +kernel
def t131282 : CertTree := (.conflictDup 1 4 4 7)
theorem t131282_ok : checkTreeNode 11 72 11 [1,4,10,8,6,7,9,3,0,2] [] [] t131282 = true := by
  decide +kernel
def t131281 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131281_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,9,3,0,2] [10] [] t131281 = true := by
  decide +kernel
def t131280 : CertTree := (.conflictDup 4 6 7 9)
theorem t131280_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,0,3,10,2] [9] [] t131280 = true := by
  decide +kernel
def t131279 : CertTree := (.conflictDup 4 6 6 8)
theorem t131279_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,10,3,0,2] [9] [] t131279 = true := by
  decide +kernel
def t131278 : CertTree := (.conflictDup 1 3 3 5)
theorem t131278_ok : checkTreeNode 11 72 11 [1,4,10,8,6,7,0,3,0,2] [9] [] t131278 = true := by
  decide +kernel
def t131277 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t131277_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,0,3,0,2] [10,9] [] t131277 = true := by
  decide +kernel
def t131276 : CertTree := (.conflictDup 4 6 7 10)
theorem t131276_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,8,3,10,2] [] [] t131276 = true := by
  decide +kernel
def t131275 : CertTree := (.conflictDup 2 4 5 7)
theorem t131275_ok : checkTreeNode 11 72 11 [1,4,10,7,6,9,8,3,0,2] [] [] t131275 = true := by
  decide +kernel
def t131274 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131274_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,8,3,0,2] [10] [] t131274 = true := by
  decide +kernel
def t131273 : CertTree := (.conflictDup 6 8 8 10)
theorem t131273_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,9,3,10,2] [] [] t131273 = true := by
  decide +kernel
def t131272 : CertTree := (.conflictDup 2 4 5 7)
theorem t131272_ok : checkTreeNode 11 72 11 [1,4,10,7,6,8,9,3,0,2] [] [] t131272 = true := by
  decide +kernel
def t131271 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131271_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,9,3,0,2] [10] [] t131271 = true := by
  decide +kernel
def t131270 : CertTree := (.conflictDup 3 5 7 9)
theorem t131270_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,0,3,10,2] [9] [] t131270 = true := by
  decide +kernel
def t131269 : CertTree := (.conflictDup 3 5 6 8)
theorem t131269_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,10,3,0,2] [9] [] t131269 = true := by
  decide +kernel
def t131268 : CertTree := (.conflictDup 1 3 4 6)
theorem t131268_ok : checkTreeNode 11 72 11 [1,4,10,7,6,8,0,3,0,2] [9] [] t131268 = true := by
  decide +kernel
def t131267 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t131267_ok : checkTreeNode 11 72 11 [1,4,0,7,6,8,0,3,0,2] [10,9] [] t131267 = true := by
  decide +kernel
def t131266 : CertTree := (.conflictDup 4 6 7 10)
theorem t131266_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,0,3,10,2] [8] [] t131266 = true := by
  decide +kernel
def t131265 : CertTree := (.conflictDup 3 5 6 8)
theorem t131265_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,10,3,0,2] [8] [] t131265 = true := by
  decide +kernel
def t131264 : CertTree := (.conflictDup 0 3 4 6)
theorem t131264_ok : checkTreeNode 11 72 11 [1,4,10,7,6,9,0,3,0,2] [8] [] t131264 = true := by
  decide +kernel
def t131263 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t131263_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,0,3,0,2] [10,8] [] t131263 = true := by
  decide +kernel
def t131262 : CertTree := (.conflictDup 0 3 8 10)
theorem t131262_ok : checkTreeNode 11 72 11 [1,4,7,9,6,8,0,3,10,2] [] [] t131262 = true := by
  decide +kernel
def t131261 : CertTree := (.conflictDup 0 4 5 8)
theorem t131261_ok : checkTreeNode 11 72 11 [1,4,7,9,6,8,10,3,0,2] [] [] t131261 = true := by
  decide +kernel
def t131260 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t131260_ok : checkTreeNode 11 72 11 [1,4,7,9,6,8,0,3,0,2] [10] [] t131260 = true := by
  decide +kernel
def t131259 : CertTree := (.branch false t167852 [(2,t167853),(4,t167854),(6,t167855)])
theorem t131259_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,0,3,7,2] [] [] t131259 = true := by
  dsimp only [t131259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167852_ok,t167853_ok,t167854_ok,t167855_ok]
  decide +kernel
def t131258 : CertTree := (.branch false t167848 [(2,t167849),(5,t167850),(6,t167851)])
theorem t131258_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,0,3,7,2] [] [] t131258 = true := by
  dsimp only [t131258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167848_ok,t167849_ok,t167850_ok,t167851_ok]
  decide +kernel
def t131257 : CertTree := (.advance 8 10 t167847)
theorem t131257_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,7,3,9,2] [] [] t131257 = true := by
  dsimp only [t131257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167847_ok]
  decide +kernel
def t131256 : CertTree := (.branch false t167844 [(2,t167845),(8,t167846)])
theorem t131256_ok : checkTreeNode 11 72 11 [1,4,0,6,8,9,7,3,0,2] [] [] t131256 = true := by
  dsimp only [t131256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167844_ok,t167845_ok,t167846_ok]
  decide +kernel
def t131255 : CertTree := (.branch false t167841 [(5,t167842),(8,t167843)])
theorem t131255_ok : checkTreeNode 11 72 11 [1,4,8,6,9,0,7,3,0,2] [] [] t131255 = true := by
  dsimp only [t131255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167841_ok,t167842_ok,t167843_ok]
  decide +kernel
def t131254 : CertTree := (.advance 7 9 t167840)
theorem t131254_ok : checkTreeNode 11 72 11 [1,4,0,6,0,7,9,3,8,2] [] [] t131254 = true := by
  dsimp only [t131254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167840_ok]
  decide +kernel
def t131253 : CertTree := (.advance 7 9 t167839)
theorem t131253_ok : checkTreeNode 11 72 11 [1,4,0,6,9,7,0,3,8,2] [] [] t131253 = true := by
  dsimp only [t131253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167839_ok]
  decide +kernel
def t131252 : CertTree := (.conflictDup 6 8 8 10)
theorem t131252_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,9,3,10,2] [] [] t131252 = true := by
  decide +kernel
def t131251 : CertTree := (.conflictDup 2 4 5 7)
theorem t131251_ok : checkTreeNode 11 72 11 [1,4,10,6,8,7,9,3,0,2] [] [] t131251 = true := by
  decide +kernel
def t131250 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131250_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,9,3,0,2] [10] [] t131250 = true := by
  decide +kernel
def t131249 : CertTree := (.conflictDup 4 6 7 10)
theorem t131249_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,0,3,10,2] [9] [] t131249 = true := by
  decide +kernel
def t131248 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131248_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,10,3,0,2] [9] [] t131248 = true := by
  decide +kernel
def t131247 : CertTree := (.conflictDup 0 3 4 6)
theorem t131247_ok : checkTreeNode 11 72 11 [1,4,10,6,8,7,0,3,0,2] [9] [] t131247 = true := by
  decide +kernel
def t131246 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t131246_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,0,3,0,2] [10,9] [] t131246 = true := by
  decide +kernel
def t131245 : CertTree := (.conflictDup 1 3 8 10)
theorem t131245_ok : checkTreeNode 11 72 11 [1,4,8,6,9,7,0,3,10,2] [] [] t131245 = true := by
  decide +kernel
def t131244 : CertTree := (.conflictDup 0 3 6 8)
theorem t131244_ok : checkTreeNode 11 72 11 [1,4,8,6,9,7,10,3,0,2] [] [] t131244 = true := by
  decide +kernel
def t131243 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t131243_ok : checkTreeNode 11 72 11 [1,4,8,6,9,7,0,3,0,2] [10] [] t131243 = true := by
  decide +kernel
def t131242 : CertTree := (.conflictDup 3 5 7 9)
theorem t131242_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,8,3,10,2] [] [] t131242 = true := by
  decide +kernel
def t131241 : CertTree := (.conflictDup 1 4 5 8)
theorem t131241_ok : checkTreeNode 11 72 11 [1,4,10,6,7,9,8,3,0,2] [] [] t131241 = true := by
  decide +kernel
def t131240 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131240_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,8,3,0,2] [10] [] t131240 = true := by
  decide +kernel
def t131239 : CertTree := (.conflictDup 3 5 6 8)
theorem t131239_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,10,3,9,2] [] [] t131239 = true := by
  decide +kernel
def t131238 : CertTree := (.conflictDup 1 3 7 10)
theorem t131238_ok : checkTreeNode 11 72 11 [1,4,10,6,7,8,0,3,9,2] [] [] t131238 = true := by
  decide +kernel
def t131237 : CertTree := (.dual 4 [(1,p 0x41ce24318818c2),(2,p 0x39ce)] [])
theorem t131237_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,0,3,9,2] [10] [] t131237 = true := by
  decide +kernel
def t131236 : CertTree := (.conflictDup 6 8 8 10)
theorem t131236_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,9,3,10,2] [] [] t131236 = true := by
  decide +kernel
def t131235 : CertTree := (.conflictDup 1 4 5 8)
theorem t131235_ok : checkTreeNode 11 72 11 [1,4,10,6,7,8,9,3,0,2] [] [] t131235 = true := by
  decide +kernel
def t131234 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131234_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,9,3,0,2] [10] [] t131234 = true := by
  decide +kernel
def t131233 : CertTree := (.conflictDup 4 6 7 10)
theorem t131233_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,0,3,10,2] [9] [] t131233 = true := by
  decide +kernel
def t131232 : CertTree := (.conflictDup 3 5 6 8)
theorem t131232_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,10,3,0,2] [9] [] t131232 = true := by
  decide +kernel
def t131231 : CertTree := (.conflictDup 0 3 4 6)
theorem t131231_ok : checkTreeNode 11 72 11 [1,4,10,6,7,8,0,3,0,2] [9] [] t131231 = true := by
  decide +kernel
def t131230 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t131230_ok : checkTreeNode 11 72 11 [1,4,0,6,7,8,0,3,0,2] [10,9] [] t131230 = true := by
  decide +kernel
def t131229 : CertTree := (.conflictDup 3 5 7 9)
theorem t131229_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,0,3,10,2] [8] [] t131229 = true := by
  decide +kernel
def t131228 : CertTree := (.conflictDup 3 5 6 8)
theorem t131228_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,10,3,0,2] [8] [] t131228 = true := by
  decide +kernel
def t131227 : CertTree := (.conflictDup 2 4 4 6)
theorem t131227_ok : checkTreeNode 11 72 11 [1,4,10,6,7,9,0,3,0,2] [8] [] t131227 = true := by
  decide +kernel
def t131226 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t131226_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,0,3,0,2] [10,8] [] t131226 = true := by
  decide +kernel
def t131225 : CertTree := (.advance 0 3 t167838)
theorem t131225_ok : checkTreeNode 11 72 11 [1,4,6,0,8,7,9,3,0,2] [] [] t131225 = true := by
  dsimp only [t131225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167838_ok]
  decide +kernel
def t131224 : CertTree := (.advance 0 3 t167837)
theorem t131224_ok : checkTreeNode 11 72 11 [1,4,6,8,9,7,0,3,0,2] [] [] t131224 = true := by
  dsimp only [t131224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167837_ok]
  decide +kernel
def t131223 : CertTree := (.advance 0 3 t167836)
theorem t131223_ok : checkTreeNode 11 72 11 [1,4,6,0,7,8,9,3,0,2] [] [] t131223 = true := by
  dsimp only [t131223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167836_ok]
  decide +kernel
def t131222 : CertTree := (.advance 0 3 t167835)
theorem t131222_ok : checkTreeNode 11 72 11 [1,4,6,8,7,0,9,3,0,2] [] [] t131222 = true := by
  dsimp only [t131222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167835_ok]
  decide +kernel
def t91604 : CertTree := (.advance 7 9 t131288)
theorem t91604_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,0,3,7,2] [] [] t91604 = true := by
  dsimp only [t91604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131288_ok]
  decide +kernel
def t91603 : CertTree := (.advance 7 9 t131287)
theorem t91603_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,0,3,7,2] [] [] t91603 = true := by
  dsimp only [t91603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131287_ok]
  decide +kernel
def t91602 : CertTree := (.conflictDup 4 6 7 10)
theorem t91602_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,7,3,9,2] [] [] t91602 = true := by
  decide +kernel
def t91601 : CertTree := (.conflictDup 3 5 5 7)
theorem t91601_ok : checkTreeNode 11 72 10 [1,4,0,9,6,8,7,3,0,2] [] [] t91601 = true := by
  decide +kernel
def t91600 : CertTree := (.conflictDup 0 3 4 6)
theorem t91600_ok : checkTreeNode 11 72 10 [1,4,9,0,6,8,7,3,0,2] [] [] t91600 = true := by
  decide +kernel
def t91599 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t91599_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,7,3,0,2] [9] [] t91599 = true := by
  decide +kernel
def t91598 : CertTree := (.conflictDup 3 5 7 10)
theorem t91598_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,7,3,9,2] [] [] t91598 = true := by
  decide +kernel
def t91597 : CertTree := (.advance 6 8 t131286)
theorem t91597_ok : checkTreeNode 11 72 10 [1,4,0,8,6,9,7,3,0,2] [] [] t91597 = true := by
  dsimp only [t91597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131286_ok]
  decide +kernel
def t91596 : CertTree := (.conflictDup 0 3 3 5)
theorem t91596_ok : checkTreeNode 11 72 10 [1,4,9,8,6,0,7,3,0,2] [] [] t91596 = true := by
  decide +kernel
def t91595 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91595_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,7,3,0,2] [9] [] t91595 = true := by
  decide +kernel
def t91594 : CertTree := (.conflictDup 1 3 7 9)
theorem t91594_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,7,3,9,2] [] [] t91594 = true := by
  decide +kernel
def t91593 : CertTree := (.advance 6 8 t131285)
theorem t91593_ok : checkTreeNode 11 72 10 [1,4,8,0,6,9,7,3,0,2] [] [] t91593 = true := by
  dsimp only [t91593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131285_ok]
  decide +kernel
def t91592 : CertTree := (.advance 6 8 t131284)
theorem t91592_ok : checkTreeNode 11 72 10 [1,4,8,9,6,0,7,3,0,2] [] [] t91592 = true := by
  dsimp only [t91592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131284_ok]
  decide +kernel
def t91591 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t91591_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,7,3,0,2] [9] [] t91591 = true := by
  decide +kernel
def t91590 : CertTree := (.conflictDup 6 8 8 10)
theorem t91590_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,8,3,9,2] [] [] t91590 = true := by
  decide +kernel
def t91589 : CertTree := (.conflictDup 3 5 5 7)
theorem t91589_ok : checkTreeNode 11 72 10 [1,4,0,9,6,7,8,3,0,2] [] [] t91589 = true := by
  decide +kernel
def t91588 : CertTree := (.conflictDup 1 3 4 6)
theorem t91588_ok : checkTreeNode 11 72 10 [1,4,9,0,6,7,8,3,0,2] [] [] t91588 = true := by
  decide +kernel
def t91587 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t91587_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,8,3,0,2] [9] [] t91587 = true := by
  decide +kernel
def t91586 : CertTree := (.conflictDup 3 5 7 10)
theorem t91586_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,0,3,9,2] [] [] t91586 = true := by
  decide +kernel
def t91585 : CertTree := (.branch false t131281 [(2,t131282),(8,t131283)])
theorem t91585_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,9,3,0,2] [] [] t91585 = true := by
  dsimp only [t91585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131281_ok,t131282_ok,t131283_ok]
  decide +kernel
def t91584 : CertTree := (.conflictDup 1 3 4 6)
theorem t91584_ok : checkTreeNode 11 72 10 [1,4,9,8,6,7,0,3,0,2] [] [] t91584 = true := by
  decide +kernel
def t91583 : CertTree := (.branch false t131277 [(2,t131278),(6,t131279),(8,t131280)])
theorem t91583_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,0,3,0,2] [9] [] t91583 = true := by
  dsimp only [t91583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131277_ok,t131278_ok,t131279_ok,t131280_ok]
  decide +kernel
def t91582 : CertTree := (.conflictDup 6 8 8 10)
theorem t91582_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,8,3,9,2] [] [] t91582 = true := by
  decide +kernel
def t91581 : CertTree := (.branch false t131274 [(2,t131275),(8,t131276)])
theorem t91581_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,8,3,0,2] [] [] t91581 = true := by
  dsimp only [t91581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131274_ok,t131275_ok,t131276_ok]
  decide +kernel
def t91580 : CertTree := (.conflictDup 1 3 3 5)
theorem t91580_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,8,3,0,2] [] [] t91580 = true := by
  decide +kernel
def t91579 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91579_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,8,3,0,2] [9] [] t91579 = true := by
  decide +kernel
def t91578 : CertTree := (.conflictDup 4 6 7 10)
theorem t91578_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,0,3,9,2] [] [] t91578 = true := by
  decide +kernel
def t91577 : CertTree := (.branch false t131271 [(2,t131272),(8,t131273)])
theorem t91577_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,9,3,0,2] [] [] t91577 = true := by
  dsimp only [t91577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131271_ok,t131272_ok,t131273_ok]
  decide +kernel
def t91576 : CertTree := (.conflictDup 0 3 4 6)
theorem t91576_ok : checkTreeNode 11 72 10 [1,4,9,7,6,8,0,3,0,2] [] [] t91576 = true := by
  decide +kernel
def t91575 : CertTree := (.branch false t131267 [(2,t131268),(6,t131269),(8,t131270)])
theorem t91575_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,0,3,0,2] [9] [] t91575 = true := by
  dsimp only [t91575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131267_ok,t131268_ok,t131269_ok,t131270_ok]
  decide +kernel
def t91574 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t91574_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,0,3,9,2] [8] [] t91574 = true := by
  decide +kernel
def t91573 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91573_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,9,3,0,2] [8] [] t91573 = true := by
  decide +kernel
def t91572 : CertTree := (.branch false t131263 [(2,t131264),(6,t131265),(8,t131266)])
theorem t91572_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,0,3,0,2] [8] [] t91572 = true := by
  dsimp only [t91572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131263_ok,t131264_ok,t131265_ok,t131266_ok]
  decide +kernel
def t91571 : CertTree := (.conflictDup 1 3 3 5)
theorem t91571_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,0,3,0,2] [8] [] t91571 = true := by
  decide +kernel
def t91570 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t91570_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,0,3,0,2] [9,8] [] t91570 = true := by
  decide +kernel
def t91569 : CertTree := (.conflictDup 1 3 8 10)
theorem t91569_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,0,3,9,2] [] [] t91569 = true := by
  decide +kernel
def t91568 : CertTree := (.conflictDup 0 3 6 8)
theorem t91568_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,9,3,0,2] [] [] t91568 = true := by
  decide +kernel
def t91567 : CertTree := (.branch false t131260 [(6,t131261),(8,t131262)])
theorem t91567_ok : checkTreeNode 11 72 10 [1,4,7,9,6,8,0,3,0,2] [] [] t91567 = true := by
  dsimp only [t91567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131260_ok,t131261_ok,t131262_ok]
  decide +kernel
def t91566 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t91566_ok : checkTreeNode 11 72 10 [1,4,7,0,6,8,0,3,0,2] [9] [] t91566 = true := by
  decide +kernel
def t91565 : CertTree := (.conflictDup 1 3 8 10)
theorem t91565_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,0,3,9,2] [] [] t91565 = true := by
  decide +kernel
def t91564 : CertTree := (.conflictDup 0 3 6 8)
theorem t91564_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,9,3,0,2] [] [] t91564 = true := by
  decide +kernel
def t91563 : CertTree := (.conflictDup 2 4 4 6)
theorem t91563_ok : checkTreeNode 11 72 10 [1,4,7,8,6,9,0,3,0,2] [] [] t91563 = true := by
  decide +kernel
def t91562 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t91562_ok : checkTreeNode 11 72 10 [1,4,7,8,6,0,0,3,0,2] [9] [] t91562 = true := by
  decide +kernel
def t91561 : CertTree := (.advance 7 9 t131259)
theorem t91561_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,0,3,7,2] [] [] t91561 = true := by
  dsimp only [t91561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131259_ok]
  decide +kernel
def t91560 : CertTree := (.advance 7 9 t131258)
theorem t91560_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,0,3,7,2] [] [] t91560 = true := by
  dsimp only [t91560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131258_ok]
  decide +kernel
def t91559 : CertTree := (.advance 6 8 t131257)
theorem t91559_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,7,3,9,2] [] [] t91559 = true := by
  dsimp only [t91559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131257_ok]
  decide +kernel
def t91558 : CertTree := (.conflictDup 3 5 5 7)
theorem t91558_ok : checkTreeNode 11 72 10 [1,4,0,6,9,8,7,3,0,2] [] [] t91558 = true := by
  decide +kernel
def t91557 : CertTree := (.conflictDup 2 4 5 7)
theorem t91557_ok : checkTreeNode 11 72 10 [1,4,9,6,0,8,7,3,0,2] [] [] t91557 = true := by
  decide +kernel
def t91556 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91556_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,7,3,0,2] [9] [] t91556 = true := by
  decide +kernel
def t91555 : CertTree := (.conflictDup 3 5 7 10)
theorem t91555_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,7,3,9,2] [] [] t91555 = true := by
  decide +kernel
def t91554 : CertTree := (.advance 6 8 t131256)
theorem t91554_ok : checkTreeNode 11 72 10 [1,4,0,6,8,9,7,3,0,2] [] [] t91554 = true := by
  dsimp only [t91554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131256_ok]
  decide +kernel
def t91553 : CertTree := (.conflictDup 0 3 3 5)
theorem t91553_ok : checkTreeNode 11 72 10 [1,4,9,6,8,0,7,3,0,2] [] [] t91553 = true := by
  decide +kernel
def t91552 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91552_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,7,3,0,2] [9] [] t91552 = true := by
  decide +kernel
def t91551 : CertTree := (.conflictDup 2 4 7 10)
theorem t91551_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,7,3,9,2] [] [] t91551 = true := by
  decide +kernel
def t91550 : CertTree := (.conflictDup 0 4 5 8)
theorem t91550_ok : checkTreeNode 11 72 10 [1,4,8,6,0,9,7,3,0,2] [] [] t91550 = true := by
  decide +kernel
def t91549 : CertTree := (.advance 6 8 t131255)
theorem t91549_ok : checkTreeNode 11 72 10 [1,4,8,6,9,0,7,3,0,2] [] [] t91549 = true := by
  dsimp only [t91549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131255_ok]
  decide +kernel
def t91548 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t91548_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,7,3,0,2] [9] [] t91548 = true := by
  decide +kernel
def t91547 : CertTree := (.advance 8 10 t131254)
theorem t91547_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,9,3,8,2] [] [] t91547 = true := by
  dsimp only [t91547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131254_ok]
  decide +kernel
def t91546 : CertTree := (.advance 8 10 t131253)
theorem t91546_ok : checkTreeNode 11 72 10 [1,4,0,6,9,7,0,3,8,2] [] [] t91546 = true := by
  dsimp only [t91546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131253_ok]
  decide +kernel
def t91545 : CertTree := (.conflictDup 1 3 7 10)
theorem t91545_ok : checkTreeNode 11 72 10 [1,4,9,6,0,7,0,3,8,2] [] [] t91545 = true := by
  decide +kernel
def t91544 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t91544_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,0,3,8,2] [9] [] t91544 = true := by
  decide +kernel
def t91543 : CertTree := (.conflictDup 6 8 8 10)
theorem t91543_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,8,3,9,2] [] [] t91543 = true := by
  decide +kernel
def t91542 : CertTree := (.conflictDup 3 5 5 7)
theorem t91542_ok : checkTreeNode 11 72 10 [1,4,0,6,9,7,8,3,0,2] [] [] t91542 = true := by
  decide +kernel
def t91541 : CertTree := (.conflictDup 2 4 5 7)
theorem t91541_ok : checkTreeNode 11 72 10 [1,4,9,6,0,7,8,3,0,2] [] [] t91541 = true := by
  decide +kernel
def t91540 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91540_ok : checkTreeNode 11 72 10 [1,4,0,6,0,7,8,3,0,2] [9] [] t91540 = true := by
  decide +kernel
def t91539 : CertTree := (.conflictDup 3 5 7 10)
theorem t91539_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,0,3,9,2] [] [] t91539 = true := by
  decide +kernel
def t91538 : CertTree := (.branch false t131250 [(2,t131251),(8,t131252)])
theorem t91538_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,9,3,0,2] [] [] t91538 = true := by
  dsimp only [t91538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131250_ok,t131251_ok,t131252_ok]
  decide +kernel
def t91537 : CertTree := (.conflictDup 2 4 4 6)
theorem t91537_ok : checkTreeNode 11 72 10 [1,4,9,6,8,7,0,3,0,2] [] [] t91537 = true := by
  decide +kernel
def t91536 : CertTree := (.branch false t131246 [(2,t131247),(6,t131248),(8,t131249)])
theorem t91536_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,0,3,0,2] [9] [] t91536 = true := by
  dsimp only [t91536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131246_ok,t131247_ok,t131248_ok,t131249_ok]
  decide +kernel
def t91535 : CertTree := (.conflictDup 2 4 7 10)
theorem t91535_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,0,3,9,2] [] [] t91535 = true := by
  decide +kernel
def t91534 : CertTree := (.conflictDup 1 3 6 8)
theorem t91534_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,9,3,0,2] [] [] t91534 = true := by
  decide +kernel
def t91533 : CertTree := (.branch false t131243 [(6,t131244),(8,t131245)])
theorem t91533_ok : checkTreeNode 11 72 10 [1,4,8,6,9,7,0,3,0,2] [] [] t91533 = true := by
  dsimp only [t91533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131243_ok,t131244_ok,t131245_ok]
  decide +kernel
def t91532 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91532_ok : checkTreeNode 11 72 10 [1,4,8,6,0,7,0,3,0,2] [9] [] t91532 = true := by
  decide +kernel
def t91531 : CertTree := (.conflictDup 6 8 8 10)
theorem t91531_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,8,3,9,2] [] [] t91531 = true := by
  decide +kernel
def t91530 : CertTree := (.branch false t131240 [(2,t131241),(8,t131242)])
theorem t91530_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,8,3,0,2] [] [] t91530 = true := by
  dsimp only [t91530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131240_ok,t131241_ok,t131242_ok]
  decide +kernel
def t91529 : CertTree := (.conflictDup 1 3 3 5)
theorem t91529_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,8,3,0,2] [] [] t91529 = true := by
  decide +kernel
def t91528 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91528_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,8,3,0,2] [9] [] t91528 = true := by
  decide +kernel
def t91527 : CertTree := (.branch false t131237 [(2,t131238),(6,t131239)])
theorem t91527_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,0,3,9,2] [] [] t91527 = true := by
  dsimp only [t91527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131237_ok,t131238_ok,t131239_ok]
  decide +kernel
def t91526 : CertTree := (.branch false t131234 [(2,t131235),(8,t131236)])
theorem t91526_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,9,3,0,2] [] [] t91526 = true := by
  dsimp only [t91526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131234_ok,t131235_ok,t131236_ok]
  decide +kernel
def t91525 : CertTree := (.conflictDup 2 4 4 6)
theorem t91525_ok : checkTreeNode 11 72 10 [1,4,9,6,7,8,0,3,0,2] [] [] t91525 = true := by
  decide +kernel
def t91524 : CertTree := (.branch false t131230 [(2,t131231),(6,t131232),(8,t131233)])
theorem t91524_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,0,3,0,2] [9] [] t91524 = true := by
  dsimp only [t91524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131230_ok,t131231_ok,t131232_ok,t131233_ok]
  decide +kernel
def t91523 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t91523_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,0,3,9,2] [8] [] t91523 = true := by
  decide +kernel
def t91522 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91522_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,9,3,0,2] [8] [] t91522 = true := by
  decide +kernel
def t91521 : CertTree := (.branch false t131226 [(2,t131227),(6,t131228),(8,t131229)])
theorem t91521_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,0,3,0,2] [8] [] t91521 = true := by
  dsimp only [t91521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131226_ok,t131227_ok,t131228_ok,t131229_ok]
  decide +kernel
def t91520 : CertTree := (.conflictDup 1 3 3 5)
theorem t91520_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,0,3,0,2] [8] [] t91520 = true := by
  decide +kernel
def t91519 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t91519_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,0,3,0,2] [9,8] [] t91519 = true := by
  decide +kernel
def t91518 : CertTree := (.conflictDup 1 3 8 10)
theorem t91518_ok : checkTreeNode 11 72 10 [1,4,7,6,0,8,0,3,9,2] [] [] t91518 = true := by
  decide +kernel
def t91517 : CertTree := (.conflictDup 0 3 6 8)
theorem t91517_ok : checkTreeNode 11 72 10 [1,4,7,6,0,8,9,3,0,2] [] [] t91517 = true := by
  decide +kernel
def t91516 : CertTree := (.conflictDup 1 4 4 6)
theorem t91516_ok : checkTreeNode 11 72 10 [1,4,7,6,9,8,0,3,0,2] [] [] t91516 = true := by
  decide +kernel
def t91515 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91515_ok : checkTreeNode 11 72 10 [1,4,7,6,0,8,0,3,0,2] [9] [] t91515 = true := by
  decide +kernel
def t91514 : CertTree := (.conflictDup 0 3 8 10)
theorem t91514_ok : checkTreeNode 11 72 10 [1,4,6,0,8,7,0,3,9,2] [] [] t91514 = true := by
  decide +kernel
def t91513 : CertTree := (.advance 1 3 t131225)
theorem t91513_ok : checkTreeNode 11 72 10 [1,4,6,0,8,7,9,3,0,2] [] [] t91513 = true := by
  dsimp only [t91513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131225_ok]
  decide +kernel
def t91512 : CertTree := (.conflictDup 2 4 4 6)
theorem t91512_ok : checkTreeNode 11 72 10 [1,4,6,9,8,7,0,3,0,2] [] [] t91512 = true := by
  decide +kernel
def t91511 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t91511_ok : checkTreeNode 11 72 10 [1,4,6,0,8,7,0,3,0,2] [9] [] t91511 = true := by
  decide +kernel
def t91510 : CertTree := (.conflictDup 0 3 8 10)
theorem t91510_ok : checkTreeNode 11 72 10 [1,4,6,8,0,7,0,3,9,2] [] [] t91510 = true := by
  decide +kernel
def t91509 : CertTree := (.conflictDup 0 4 5 8)
theorem t91509_ok : checkTreeNode 11 72 10 [1,4,6,8,0,7,9,3,0,2] [] [] t91509 = true := by
  decide +kernel
def t91508 : CertTree := (.advance 1 3 t131224)
theorem t91508_ok : checkTreeNode 11 72 10 [1,4,6,8,9,7,0,3,0,2] [] [] t91508 = true := by
  dsimp only [t91508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131224_ok]
  decide +kernel
def t91507 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91507_ok : checkTreeNode 11 72 10 [1,4,6,8,0,7,0,3,0,2] [9] [] t91507 = true := by
  decide +kernel
def t91506 : CertTree := (.conflictDup 0 3 8 10)
theorem t91506_ok : checkTreeNode 11 72 10 [1,4,6,0,7,8,0,3,9,2] [] [] t91506 = true := by
  decide +kernel
def t91505 : CertTree := (.advance 1 3 t131223)
theorem t91505_ok : checkTreeNode 11 72 10 [1,4,6,0,7,8,9,3,0,2] [] [] t91505 = true := by
  dsimp only [t91505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131223_ok]
  decide +kernel
def t91504 : CertTree := (.conflictDup 2 4 4 6)
theorem t91504_ok : checkTreeNode 11 72 10 [1,4,6,9,7,8,0,3,0,2] [] [] t91504 = true := by
  decide +kernel
def t91503 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t91503_ok : checkTreeNode 11 72 10 [1,4,6,0,7,8,0,3,0,2] [9] [] t91503 = true := by
  decide +kernel
def t91502 : CertTree := (.conflictDup 0 3 8 10)
theorem t91502_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,0,3,9,2] [] [] t91502 = true := by
  decide +kernel
def t91501 : CertTree := (.advance 1 3 t131222)
theorem t91501_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,9,3,0,2] [] [] t91501 = true := by
  dsimp only [t91501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131222_ok]
  decide +kernel
def t91500 : CertTree := (.dual 10000 [(1364,p 0x2a525044839839ca),(454,p 0x1529282241cc),(682,p 0x1529281e39cc)] [])
theorem t91500_ok : checkTreeNode 11 72 10 [1,4,6,8,7,9,0,3,0,2] [] [] t91500 = true := by
  decide +kernel
def t91499 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t91499_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,0,3,0,2] [9] [] t91499 = true := by
  decide +kernel
def t91498 : CertTree := (.conflictDup 0 3 8 10)
theorem t91498_ok : checkTreeNode 11 72 10 [1,4,6,7,0,8,0,3,9,2] [] [] t91498 = true := by
  decide +kernel
def t91497 : CertTree := (.conflictDup 1 4 5 7)
theorem t91497_ok : checkTreeNode 11 72 10 [1,4,6,7,0,8,9,3,0,2] [] [] t91497 = true := by
  decide +kernel
def t91496 : CertTree := (.conflictDup 1 4 4 6)
theorem t91496_ok : checkTreeNode 11 72 10 [1,4,6,7,9,8,0,3,0,2] [] [] t91496 = true := by
  decide +kernel
def t91495 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91495_ok : checkTreeNode 11 72 10 [1,4,6,7,0,8,0,3,0,2] [9] [] t91495 = true := by
  decide +kernel
def t55304 : CertTree := (.dual 4 [(1,p 0x78c628b1c318818c2),(1,p 0x18c61218c6),(1,p 0x2108)] [])
theorem t55304_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,8,3,7,2] [] [] t55304 = true := by
  decide +kernel
def t55303 : CertTree := (.advance 8 10 t91604)
theorem t55303_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,0,3,7,2] [] [] t55303 = true := by
  dsimp only [t55303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91604_ok]
  decide +kernel
def t55302 : CertTree := (.advance 8 10 t91603)
theorem t55302_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,0,3,7,2] [] [] t55302 = true := by
  dsimp only [t55302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91603_ok]
  decide +kernel
def t55301 : CertTree := (.conflictDup 1 3 7 10)
theorem t55301_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,0,3,7,2] [] [] t55301 = true := by
  decide +kernel
def t55300 : CertTree := (.dual 5 [(1,p 0x1e68c628b1c318818c2),(1,p 0x3cd18c51618c6),(1,p 0xf18c61218c6)] [])
theorem t55300_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,0,3,7,2] [8] [] t55300 = true := by
  decide +kernel
def t55299 : CertTree := (.conflictDup 6 8 8 10)
theorem t55299_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,7,3,8,2] [] [] t55299 = true := by
  decide +kernel
def t55298 : CertTree := (.branch false t91599 [(2,t91600),(3,t91601),(8,t91602)])
theorem t55298_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,7,3,0,2] [] [] t55298 = true := by
  dsimp only [t55298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91599_ok,t91600_ok,t91601_ok,t91602_ok]
  decide +kernel
def t55297 : CertTree := (.branch false t91595 [(2,t91596),(5,t91597),(8,t91598)])
theorem t55297_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,7,3,0,2] [] [] t55297 = true := by
  dsimp only [t55297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91595_ok,t91596_ok,t91597_ok,t91598_ok]
  decide +kernel
def t55296 : CertTree := (.branch false t91591 [(3,t91592),(5,t91593),(8,t91594)])
theorem t55296_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,7,3,0,2] [] [] t55296 = true := by
  dsimp only [t55296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91591_ok,t91592_ok,t91593_ok,t91594_ok]
  decide +kernel
def t55295 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t55295_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,7,3,0,2] [8] [] t55295 = true := by
  decide +kernel
def t55294 : CertTree := (.conflictDup 4 6 7 10)
theorem t55294_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,0,3,8,2] [] [] t55294 = true := by
  decide +kernel
def t55293 : CertTree := (.branch false t91587 [(2,t91588),(3,t91589),(8,t91590)])
theorem t55293_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,8,3,0,2] [] [] t55293 = true := by
  dsimp only [t55293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91587_ok,t91588_ok,t91589_ok,t91590_ok]
  decide +kernel
def t55292 : CertTree := (.branch false t91583 [(2,t91584),(6,t91585),(8,t91586)])
theorem t55292_ok : checkTreeNode 11 72 9 [1,4,0,8,6,7,0,3,0,2] [] [] t55292 = true := by
  dsimp only [t55292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91583_ok,t91584_ok,t91585_ok,t91586_ok]
  decide +kernel
def t55291 : CertTree := (.conflictDup 0 3 4 6)
theorem t55291_ok : checkTreeNode 11 72 9 [1,4,8,0,6,7,0,3,0,2] [] [] t55291 = true := by
  decide +kernel
def t55290 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d24318818c2)] [])
theorem t55290_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,0,3,0,2] [8] [] t55290 = true := by
  decide +kernel
def t55289 : CertTree := (.conflictDup 3 5 7 10)
theorem t55289_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,0,3,8,2] [] [] t55289 = true := by
  decide +kernel
def t55288 : CertTree := (.branch false t91579 [(2,t91580),(5,t91581),(8,t91582)])
theorem t55288_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,8,3,0,2] [] [] t55288 = true := by
  dsimp only [t55288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91579_ok,t91580_ok,t91581_ok,t91582_ok]
  decide +kernel
def t55287 : CertTree := (.branch false t91575 [(2,t91576),(6,t91577),(8,t91578)])
theorem t55287_ok : checkTreeNode 11 72 9 [1,4,0,7,6,8,0,3,0,2] [] [] t55287 = true := by
  dsimp only [t55287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91575_ok,t91576_ok,t91577_ok,t91578_ok]
  decide +kernel
def t55286 : CertTree := (.conflictDup 0 3 3 5)
theorem t55286_ok : checkTreeNode 11 72 9 [1,4,8,7,6,0,0,3,0,2] [] [] t55286 = true := by
  decide +kernel
def t55285 : CertTree := (.branch false t91570 [(2,t91571),(5,t91572),(6,t91573),(8,t91574)])
theorem t55285_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,0,3,0,2] [8] [] t55285 = true := by
  dsimp only [t55285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91570_ok,t91571_ok,t91572_ok,t91573_ok,t91574_ok]
  decide +kernel
def t55284 : CertTree := (.conflictDup 1 3 7 9)
theorem t55284_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,0,3,8,2] [] [] t55284 = true := by
  decide +kernel
def t55283 : CertTree := (.conflictDup 1 3 6 8)
theorem t55283_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,8,3,0,2] [] [] t55283 = true := by
  decide +kernel
def t55282 : CertTree := (.branch false t91566 [(3,t91567),(6,t91568),(8,t91569)])
theorem t55282_ok : checkTreeNode 11 72 9 [1,4,7,0,6,8,0,3,0,2] [] [] t55282 = true := by
  dsimp only [t55282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91566_ok,t91567_ok,t91568_ok,t91569_ok]
  decide +kernel
def t55281 : CertTree := (.branch false t91562 [(5,t91563),(6,t91564),(8,t91565)])
theorem t55281_ok : checkTreeNode 11 72 9 [1,4,7,8,6,0,0,3,0,2] [] [] t55281 = true := by
  dsimp only [t55281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91562_ok,t91563_ok,t91564_ok,t91565_ok]
  decide +kernel
def t55280 : CertTree := (.dual 10000 [(806,p 0xa94941544831468c41852082902),(323,p 0x2a525044f18c5162106),(645,p 0xa9494113c63142108),(323,p 0xa9494113463142108)] [])
theorem t55280_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,0,3,0,2] [8] [] t55280 = true := by
  decide +kernel
def t55279 : CertTree := (.dual 1 [(1,p 0x34529418c6)] [])
theorem t55279_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,8,3,7,2] [] [] t55279 = true := by
  decide +kernel
def t55278 : CertTree := (.advance 8 10 t91561)
theorem t55278_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,0,3,7,2] [] [] t55278 = true := by
  dsimp only [t55278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91561_ok]
  decide +kernel
def t55277 : CertTree := (.advance 8 10 t91560)
theorem t55277_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,0,3,7,2] [] [] t55277 = true := by
  dsimp only [t55277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91560_ok]
  decide +kernel
def t55276 : CertTree := (.conflictDup 1 3 7 10)
theorem t55276_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,0,3,7,2] [] [] t55276 = true := by
  decide +kernel
def t55275 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t55275_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,0,3,7,2] [8] [] t55275 = true := by
  decide +kernel
def t55274 : CertTree := (.conflictDup 6 8 8 10)
theorem t55274_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,7,3,8,2] [] [] t55274 = true := by
  decide +kernel
def t55273 : CertTree := (.branch false t91556 [(2,t91557),(4,t91558),(8,t91559)])
theorem t55273_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,7,3,0,2] [] [] t55273 = true := by
  dsimp only [t55273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91556_ok,t91557_ok,t91558_ok,t91559_ok]
  decide +kernel
def t55272 : CertTree := (.branch false t91552 [(2,t91553),(5,t91554),(8,t91555)])
theorem t55272_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,7,3,0,2] [] [] t55272 = true := by
  dsimp only [t55272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91552_ok,t91553_ok,t91554_ok,t91555_ok]
  decide +kernel
def t55271 : CertTree := (.branch false t91548 [(4,t91549),(5,t91550),(8,t91551)])
theorem t55271_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,7,3,0,2] [] [] t55271 = true := by
  dsimp only [t55271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91548_ok,t91549_ok,t91550_ok,t91551_ok]
  decide +kernel
def t55270 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t55270_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,7,3,0,2] [8] [] t55270 = true := by
  decide +kernel
def t55269 : CertTree := (.branch false t91544 [(2,t91545),(4,t91546),(6,t91547)])
theorem t55269_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,0,3,8,2] [] [] t55269 = true := by
  dsimp only [t55269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91544_ok,t91545_ok,t91546_ok,t91547_ok]
  decide +kernel
def t55268 : CertTree := (.branch false t91540 [(2,t91541),(4,t91542),(8,t91543)])
theorem t55268_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,8,3,0,2] [] [] t55268 = true := by
  dsimp only [t55268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91540_ok,t91541_ok,t91542_ok,t91543_ok]
  decide +kernel
def t55267 : CertTree := (.branch false t91536 [(2,t91537),(6,t91538),(8,t91539)])
theorem t55267_ok : checkTreeNode 11 72 9 [1,4,0,6,8,7,0,3,0,2] [] [] t55267 = true := by
  dsimp only [t55267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91536_ok,t91537_ok,t91538_ok,t91539_ok]
  decide +kernel
def t55266 : CertTree := (.branch false t91532 [(4,t91533),(6,t91534),(8,t91535)])
theorem t55266_ok : checkTreeNode 11 72 9 [1,4,8,6,0,7,0,3,0,2] [] [] t55266 = true := by
  dsimp only [t55266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91532_ok,t91533_ok,t91534_ok,t91535_ok]
  decide +kernel
def t55265 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t55265_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,0,3,0,2] [8] [] t55265 = true := by
  decide +kernel
def t55264 : CertTree := (.conflictDup 3 5 7 10)
theorem t55264_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,0,3,8,2] [] [] t55264 = true := by
  decide +kernel
def t55263 : CertTree := (.branch false t91528 [(2,t91529),(5,t91530),(8,t91531)])
theorem t55263_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,8,3,0,2] [] [] t55263 = true := by
  dsimp only [t55263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91528_ok,t91529_ok,t91530_ok,t91531_ok]
  decide +kernel
def t55262 : CertTree := (.branch false t91524 [(2,t91525),(6,t91526),(8,t91527)])
theorem t55262_ok : checkTreeNode 11 72 9 [1,4,0,6,7,8,0,3,0,2] [] [] t55262 = true := by
  dsimp only [t55262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91524_ok,t91525_ok,t91526_ok,t91527_ok]
  decide +kernel
def t55261 : CertTree := (.conflictDup 0 3 3 5)
theorem t55261_ok : checkTreeNode 11 72 9 [1,4,8,6,7,0,0,3,0,2] [] [] t55261 = true := by
  decide +kernel
def t55260 : CertTree := (.branch false t91519 [(2,t91520),(5,t91521),(6,t91522),(8,t91523)])
theorem t55260_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,0,3,0,2] [8] [] t55260 = true := by
  dsimp only [t55260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91519_ok,t91520_ok,t91521_ok,t91522_ok,t91523_ok]
  decide +kernel
def t55259 : CertTree := (.conflictDup 2 4 7 10)
theorem t55259_ok : checkTreeNode 11 72 9 [1,4,7,6,0,0,0,3,8,2] [] [] t55259 = true := by
  decide +kernel
def t55258 : CertTree := (.conflictDup 1 3 6 8)
theorem t55258_ok : checkTreeNode 11 72 9 [1,4,7,6,0,0,8,3,0,2] [] [] t55258 = true := by
  decide +kernel
def t55257 : CertTree := (.branch false t91515 [(4,t91516),(6,t91517),(8,t91518)])
theorem t55257_ok : checkTreeNode 11 72 9 [1,4,7,6,0,8,0,3,0,2] [] [] t55257 = true := by
  dsimp only [t55257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91515_ok,t91516_ok,t91517_ok,t91518_ok]
  decide +kernel
def t55256 : CertTree := (.dual 10001 [(1667,p 0xa9494114463143188),(833,p 0x54a4a089a318a)] [])
theorem t55256_ok : checkTreeNode 11 72 9 [1,4,7,6,8,0,0,3,0,2] [] [] t55256 = true := by
  decide +kernel
def t55255 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t55255_ok : checkTreeNode 11 72 9 [1,4,7,6,0,0,0,3,0,2] [8] [] t55255 = true := by
  decide +kernel
def t55254 : CertTree := (.conflictDup 1 3 8 10)
theorem t55254_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,0,3,8,2] [] [] t55254 = true := by
  decide +kernel
def t55253 : CertTree := (.conflictDup 0 3 6 8)
theorem t55253_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,8,3,0,2] [] [] t55253 = true := by
  decide +kernel
def t55252 : CertTree := (.branch false t91511 [(3,t91512),(6,t91513),(8,t91514)])
theorem t55252_ok : checkTreeNode 11 72 9 [1,4,6,0,8,7,0,3,0,2] [] [] t55252 = true := by
  dsimp only [t55252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91511_ok,t91512_ok,t91513_ok,t91514_ok]
  decide +kernel
def t55251 : CertTree := (.branch false t91507 [(4,t91508),(6,t91509),(8,t91510)])
theorem t55251_ok : checkTreeNode 11 72 9 [1,4,6,8,0,7,0,3,0,2] [] [] t55251 = true := by
  dsimp only [t55251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91507_ok,t91508_ok,t91509_ok,t91510_ok]
  decide +kernel
def t55250 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t55250_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,0,3,0,2] [8] [] t55250 = true := by
  decide +kernel
def t55249 : CertTree := (.conflictDup 1 3 8 10)
theorem t55249_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,0,3,8,2] [] [] t55249 = true := by
  decide +kernel
def t55248 : CertTree := (.conflictDup 0 3 6 8)
theorem t55248_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,8,3,0,2] [] [] t55248 = true := by
  decide +kernel
def t55247 : CertTree := (.branch false t91503 [(3,t91504),(6,t91505),(8,t91506)])
theorem t55247_ok : checkTreeNode 11 72 9 [1,4,6,0,7,8,0,3,0,2] [] [] t55247 = true := by
  dsimp only [t55247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91503_ok,t91504_ok,t91505_ok,t91506_ok]
  decide +kernel
def t55246 : CertTree := (.branch false t91499 [(5,t91500),(6,t91501),(8,t91502)])
theorem t55246_ok : checkTreeNode 11 72 9 [1,4,6,8,7,0,0,3,0,2] [] [] t55246 = true := by
  dsimp only [t55246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91499_ok,t91500_ok,t91501_ok,t91502_ok]
  decide +kernel
def t55245 : CertTree := (.dual 10000 [(806,p 0xa94941544831468c41852082902),(323,p 0x2a525044f18c5162106),(645,p 0xa9494113c63142108),(323,p 0xa9494113463142108)] [])
theorem t55245_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,0,3,0,2] [8] [] t55245 = true := by
  decide +kernel
def t55244 : CertTree := (.conflictDup 1 3 8 10)
theorem t55244_ok : checkTreeNode 11 72 9 [1,4,6,7,0,0,0,3,8,2] [] [] t55244 = true := by
  decide +kernel
def t55243 : CertTree := (.conflictDup 0 3 6 8)
theorem t55243_ok : checkTreeNode 11 72 9 [1,4,6,7,0,0,8,3,0,2] [] [] t55243 = true := by
  decide +kernel
def t55242 : CertTree := (.branch false t91495 [(4,t91496),(6,t91497),(8,t91498)])
theorem t55242_ok : checkTreeNode 11 72 9 [1,4,6,7,0,8,0,3,0,2] [] [] t55242 = true := by
  dsimp only [t55242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91495_ok,t91496_ok,t91497_ok,t91498_ok]
  decide +kernel
def t55241 : CertTree := (.dual 10001 [(1667,p 0xa9494114463143188),(833,p 0x54a4a089a318a)] [])
theorem t55241_ok : checkTreeNode 11 72 9 [1,4,6,7,8,0,0,3,0,2] [] [] t55241 = true := by
  decide +kernel
def t55240 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t55240_ok : checkTreeNode 11 72 9 [1,4,6,7,0,0,0,3,0,2] [8] [] t55240 = true := by
  decide +kernel
def t28499 : CertTree := (.branch false t55300 [(2,t55301),(3,t55302),(5,t55303),(6,t55304)])
theorem t28499_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,0,3,7,2] [] [] t28499 = true := by
  dsimp only [t28499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55300_ok,t55301_ok,t55302_ok,t55303_ok,t55304_ok]
  decide +kernel
def t28498 : CertTree := (.branch false t55295 [(2,t55296),(3,t55297),(5,t55298),(8,t55299)])
theorem t28498_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,7,3,0,2] [] [] t28498 = true := by
  dsimp only [t28498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55295_ok,t55296_ok,t55297_ok,t55298_ok,t55299_ok]
  decide +kernel
def t28497 : CertTree := (.branch false t55290 [(2,t55291),(3,t55292),(6,t55293),(8,t55294)])
theorem t28497_ok : checkTreeNode 11 72 8 [1,4,0,0,6,7,0,3,0,2] [] [] t28497 = true := by
  dsimp only [t28497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55290_ok,t55291_ok,t55292_ok,t55293_ok,t55294_ok]
  decide +kernel
def t28496 : CertTree := (.branch false t55285 [(2,t55286),(5,t55287),(6,t55288),(8,t55289)])
theorem t28496_ok : checkTreeNode 11 72 8 [1,4,0,7,6,0,0,3,0,2] [] [] t28496 = true := by
  dsimp only [t28496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55285_ok,t55286_ok,t55287_ok,t55288_ok,t55289_ok]
  decide +kernel
def t28495 : CertTree := (.branch false t55280 [(3,t55281),(5,t55282),(6,t55283),(8,t55284)])
theorem t28495_ok : checkTreeNode 11 72 8 [1,4,7,0,6,0,0,3,0,2] [] [] t28495 = true := by
  dsimp only [t28495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55280_ok,t55281_ok,t55282_ok,t55283_ok,t55284_ok]
  decide +kernel
def t28494 : CertTree := (.dual 5001 [(278,p 0x1529282a890628f2c518828c2),(833,p 0x1529282278c628b1c318818c2),(278,p 0x63182108)] [])
theorem t28494_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,0,3,0,2] [7] [] t28494 = true := by
  decide +kernel
def t28493 : CertTree := (.branch false t55275 [(2,t55276),(4,t55277),(5,t55278),(6,t55279)])
theorem t28493_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,0,3,7,2] [] [] t28493 = true := by
  dsimp only [t28493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55275_ok,t55276_ok,t55277_ok,t55278_ok,t55279_ok]
  decide +kernel
def t28492 : CertTree := (.branch false t55270 [(2,t55271),(4,t55272),(5,t55273),(8,t55274)])
theorem t28492_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,7,3,0,2] [] [] t28492 = true := by
  dsimp only [t28492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55270_ok,t55271_ok,t55272_ok,t55273_ok,t55274_ok]
  decide +kernel
def t28491 : CertTree := (.branch false t55265 [(2,t55266),(4,t55267),(6,t55268),(8,t55269)])
theorem t28491_ok : checkTreeNode 11 72 8 [1,4,0,6,0,7,0,3,0,2] [] [] t28491 = true := by
  dsimp only [t28491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55265_ok,t55266_ok,t55267_ok,t55268_ok,t55269_ok]
  decide +kernel
def t28490 : CertTree := (.branch false t55260 [(2,t55261),(5,t55262),(6,t55263),(8,t55264)])
theorem t28490_ok : checkTreeNode 11 72 8 [1,4,0,6,7,0,0,3,0,2] [] [] t28490 = true := by
  dsimp only [t28490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55260_ok,t55261_ok,t55262_ok,t55263_ok,t55264_ok]
  decide +kernel
def t28489 : CertTree := (.branch false t55255 [(4,t55256),(5,t55257),(6,t55258),(8,t55259)])
theorem t28489_ok : checkTreeNode 11 72 8 [1,4,7,6,0,0,0,3,0,2] [] [] t28489 = true := by
  dsimp only [t28489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55255_ok,t55256_ok,t55257_ok,t55258_ok,t55259_ok]
  decide +kernel
def t28488 : CertTree := (.dual 16 [(2,p 0x1529282a89e31482c418820c2),(1,p 0xa94941134d14a40e18c4)] [])
theorem t28488_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,0,3,0,2] [7] [] t28488 = true := by
  decide +kernel
def t28487 : CertTree := (.conflictDup 1 3 7 9)
theorem t28487_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,0,3,7,2] [] [] t28487 = true := by
  decide +kernel
def t28486 : CertTree := (.conflictDup 1 3 6 8)
theorem t28486_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,7,3,0,2] [] [] t28486 = true := by
  decide +kernel
def t28485 : CertTree := (.branch false t55250 [(3,t55251),(4,t55252),(6,t55253),(8,t55254)])
theorem t28485_ok : checkTreeNode 11 72 8 [1,4,6,0,0,7,0,3,0,2] [] [] t28485 = true := by
  dsimp only [t28485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55250_ok,t55251_ok,t55252_ok,t55253_ok,t55254_ok]
  decide +kernel
def t28484 : CertTree := (.branch false t55245 [(3,t55246),(5,t55247),(6,t55248),(8,t55249)])
theorem t28484_ok : checkTreeNode 11 72 8 [1,4,6,0,7,0,0,3,0,2] [] [] t28484 = true := by
  dsimp only [t28484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55245_ok,t55246_ok,t55247_ok,t55248_ok,t55249_ok]
  decide +kernel
def t28483 : CertTree := (.branch false t55240 [(4,t55241),(5,t55242),(6,t55243),(8,t55244)])
theorem t28483_ok : checkTreeNode 11 72 8 [1,4,6,7,0,0,0,3,0,2] [] [] t28483 = true := by
  dsimp only [t28483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55240_ok,t55241_ok,t55242_ok,t55243_ok,t55244_ok]
  decide +kernel
def t28482 : CertTree := (.dual 10002 [(395,p 0x1529282aaa268a41852082102),(789,p 0x1529282a89a58a41852082102),(132,p 0xa94941144d24420c2104),(263,p 0xa94941134d24420c2104),(132,p 0x1529282269a2108),(1842,p 0x1a294a),(131,p 0x318c)] [])
theorem t28482_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,0,3,0,2] [7] [] t28482 = true := by
  decide +kernel
def t11889 : CertTree := (.branch false t28494 [(2,t28495),(3,t28496),(5,t28497),(6,t28498),(8,t28499)])
theorem t11889_ok : checkTreeNode 11 72 7 [1,4,0,0,6,0,0,3,0,2] [] [] t11889 = true := by
  dsimp only [t11889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28494_ok,t28495_ok,t28496_ok,t28497_ok,t28498_ok,t28499_ok]
  decide +kernel
def t11888 : CertTree := (.branch false t28488 [(2,t28489),(4,t28490),(5,t28491),(6,t28492),(8,t28493)])
theorem t11888_ok : checkTreeNode 11 72 7 [1,4,0,6,0,0,0,3,0,2] [] [] t11888 = true := by
  dsimp only [t11888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28488_ok,t28489_ok,t28490_ok,t28491_ok,t28492_ok,t28493_ok]
  decide +kernel
def t11887 : CertTree := (.branch false t28482 [(3,t28483),(4,t28484),(5,t28485),(6,t28486),(8,t28487)])
theorem t11887_ok : checkTreeNode 11 72 7 [1,4,6,0,0,0,0,3,0,2] [] [] t11887 = true := by
  dsimp only [t11887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28482_ok,t28483_ok,t28484_ok,t28485_ok,t28486_ok,t28487_ok]
  decide +kernel
end Pure11L72
