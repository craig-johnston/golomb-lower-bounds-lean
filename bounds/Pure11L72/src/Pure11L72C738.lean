import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226797 : CertTree := (.conflictDup 2 4 7 10)
theorem t226797_ok : checkTreeNode 11 72 16 [1,3,6,15,8,5,11,7,12,2] [] [] t226797 = true := by
  decide +kernel
def t226796 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t226796_ok : checkTreeNode 11 72 16 [1,3,6,0,8,5,11,7,12,2] [15] [] t226796 = true := by
  decide +kernel
def t222487 : CertTree := (.conflictDup 4 6 8 10)
theorem t222487_ok : checkTreeNode 11 72 15 [1,3,6,12,11,5,8,7,14,2] [] [] t222487 = true := by
  decide +kernel
def t222486 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t222486_ok : checkTreeNode 11 72 15 [1,3,6,12,11,5,8,7,0,2] [14] [] t222486 = true := by
  decide +kernel
def t222485 : CertTree := (.branch false t226796 [(3,t226797)])
theorem t222485_ok : checkTreeNode 11 72 15 [1,3,6,0,8,5,11,7,12,2] [] [] t222485 = true := by
  dsimp only [t222485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226796_ok,t226797_ok]
  decide +kernel
def t212452 : CertTree := (.branch false t222486 [(8,t222487)])
theorem t212452_ok : checkTreeNode 11 72 14 [1,3,6,12,11,5,8,7,0,2] [] [] t212452 = true := by
  dsimp only [t212452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222486_ok,t222487_ok]
  decide +kernel
def t212451 : CertTree := (.advance 8 10 t222485)
theorem t212451_ok : checkTreeNode 11 72 14 [1,3,6,0,8,5,11,7,12,2] [] [] t212451 = true := by
  dsimp only [t212451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222485_ok]
  decide +kernel
def t212450 : CertTree := (.conflictDup 6 8 8 10)
theorem t212450_ok : checkTreeNode 11 72 14 [1,3,6,0,11,5,7,8,13,2] [] [] t212450 = true := by
  decide +kernel
def t212449 : CertTree := (.conflictDup 0 4 4 7)
theorem t212449_ok : checkTreeNode 11 72 14 [1,3,6,13,11,5,7,8,0,2] [] [] t212449 = true := by
  decide +kernel
def t212448 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t212448_ok : checkTreeNode 11 72 14 [1,3,6,0,11,5,7,8,0,2] [13] [] t212448 = true := by
  decide +kernel
def t212447 : CertTree := (.conflictDup 4 7 7 10)
theorem t212447_ok : checkTreeNode 11 72 14 [1,3,6,0,7,5,11,8,13,2] [] [] t212447 = true := by
  decide +kernel
def t212446 : CertTree := (.conflictDup 2 4 6 8)
theorem t212446_ok : checkTreeNode 11 72 14 [1,3,6,13,7,5,11,8,0,2] [] [] t212446 = true := by
  decide +kernel
def t212445 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t212445_ok : checkTreeNode 11 72 14 [1,3,6,0,7,5,11,8,0,2] [13] [] t212445 = true := by
  decide +kernel
def t212444 : CertTree := (.conflictDup 3 6 7 10)
theorem t212444_ok : checkTreeNode 11 72 14 [1,3,6,11,7,5,0,8,13,2] [] [] t212444 = true := by
  decide +kernel
def t212443 : CertTree := (.conflictDup 0 4 6 8)
theorem t212443_ok : checkTreeNode 11 72 14 [1,3,6,11,7,5,13,8,0,2] [] [] t212443 = true := by
  decide +kernel
def t212442 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t212442_ok : checkTreeNode 11 72 14 [1,3,6,11,7,5,0,8,0,2] [13] [] t212442 = true := by
  decide +kernel
def t192651 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192651_ok : checkTreeNode 11 72 13 [1,3,6,0,11,5,8,7,12,2] [] [] t192651 = true := by
  decide +kernel
def t192650 : CertTree := (.advance 5 7 t212452)
theorem t192650_ok : checkTreeNode 11 72 13 [1,3,6,12,11,5,8,7,0,2] [] [] t192650 = true := by
  dsimp only [t192650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212452_ok]
  decide +kernel
def t192649 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192649_ok : checkTreeNode 11 72 13 [1,3,6,0,11,5,8,7,0,2] [12] [] t192649 = true := by
  decide +kernel
def t192648 : CertTree := (.advance 4 6 t212451)
theorem t192648_ok : checkTreeNode 11 72 13 [1,3,6,0,8,5,11,7,12,2] [] [] t192648 = true := by
  dsimp only [t192648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212451_ok]
  decide +kernel
def t192647 : CertTree := (.conflictDup 2 4 6 8)
theorem t192647_ok : checkTreeNode 11 72 13 [1,3,6,12,8,5,11,7,0,2] [] [] t192647 = true := by
  decide +kernel
def t192646 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192646_ok : checkTreeNode 11 72 13 [1,3,6,0,8,5,11,7,0,2] [12] [] t192646 = true := by
  decide +kernel
def t192645 : CertTree := (.conflictDup 0 4 7 10)
theorem t192645_ok : checkTreeNode 11 72 13 [1,3,6,11,8,5,0,7,12,2] [] [] t192645 = true := by
  decide +kernel
def t192644 : CertTree := (.conflictDup 3 5 6 8)
theorem t192644_ok : checkTreeNode 11 72 13 [1,3,6,11,8,5,12,7,0,2] [] [] t192644 = true := by
  decide +kernel
def t192643 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192643_ok : checkTreeNode 11 72 13 [1,3,6,11,8,5,0,7,0,2] [12] [] t192643 = true := by
  decide +kernel
def t192642 : CertTree := (.conflictDup 2 4 8 10)
theorem t192642_ok : checkTreeNode 11 72 13 [1,3,6,8,11,5,0,7,12,2] [] [] t192642 = true := by
  decide +kernel
def t192641 : CertTree := (.conflictDup 3 5 6 8)
theorem t192641_ok : checkTreeNode 11 72 13 [1,3,6,8,11,5,12,7,0,2] [] [] t192641 = true := by
  decide +kernel
def t192640 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192640_ok : checkTreeNode 11 72 13 [1,3,6,8,11,5,0,7,0,2] [12] [] t192640 = true := by
  decide +kernel
def t192639 : CertTree := (.branch false t212448 [(3,t212449),(8,t212450)])
theorem t192639_ok : checkTreeNode 11 72 13 [1,3,6,0,11,5,7,8,0,2] [] [] t192639 = true := by
  dsimp only [t192639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212448_ok,t212449_ok,t212450_ok]
  decide +kernel
def t192638 : CertTree := (.branch false t212445 [(3,t212446),(8,t212447)])
theorem t192638_ok : checkTreeNode 11 72 13 [1,3,6,0,7,5,11,8,0,2] [] [] t192638 = true := by
  dsimp only [t192638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212445_ok,t212446_ok,t212447_ok]
  decide +kernel
def t192637 : CertTree := (.branch false t212442 [(6,t212443),(8,t212444)])
theorem t192637_ok : checkTreeNode 11 72 13 [1,3,6,11,7,5,0,8,0,2] [] [] t192637 = true := by
  dsimp only [t192637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212442_ok,t212443_ok,t212444_ok]
  decide +kernel
def t163486 : CertTree := (.conflictDup 5 7 8 10)
theorem t163486_ok : checkTreeNode 11 72 12 [1,3,6,0,0,5,8,7,11,2] [] [] t163486 = true := by
  decide +kernel
def t163485 : CertTree := (.branch false t192649 [(3,t192650),(8,t192651)])
theorem t163485_ok : checkTreeNode 11 72 12 [1,3,6,0,11,5,8,7,0,2] [] [] t163485 = true := by
  dsimp only [t163485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192649_ok,t192650_ok,t192651_ok]
  decide +kernel
def t163484 : CertTree := (.conflictDup 1 4 5 8)
theorem t163484_ok : checkTreeNode 11 72 12 [1,3,6,11,0,5,8,7,0,2] [] [] t163484 = true := by
  decide +kernel
def t163483 : CertTree := (.dual 8 [(1,p 0x2a525029271e68a41842082102),(1,p 0x29291a2108)] [])
theorem t163483_ok : checkTreeNode 11 72 12 [1,3,6,0,0,5,8,7,0,2] [11] [] t163483 = true := by
  decide +kernel
def t163482 : CertTree := (.conflictDup 4 6 8 10)
theorem t163482_ok : checkTreeNode 11 72 12 [1,3,6,0,8,5,0,7,11,2] [] [] t163482 = true := by
  decide +kernel
def t163481 : CertTree := (.branch false t192646 [(3,t192647),(8,t192648)])
theorem t163481_ok : checkTreeNode 11 72 12 [1,3,6,0,8,5,11,7,0,2] [] [] t163481 = true := by
  dsimp only [t163481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192646_ok,t192647_ok,t192648_ok]
  decide +kernel
def t163480 : CertTree := (.branch false t192643 [(6,t192644),(8,t192645)])
theorem t163480_ok : checkTreeNode 11 72 12 [1,3,6,11,8,5,0,7,0,2] [] [] t163480 = true := by
  dsimp only [t163480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192643_ok,t192644_ok,t192645_ok]
  decide +kernel
def t163479 : CertTree := (.dual 2 [(1,p 0x14948739c2108)] [])
theorem t163479_ok : checkTreeNode 11 72 12 [1,3,6,0,8,5,0,7,0,2] [11] [] t163479 = true := by
  decide +kernel
def t163478 : CertTree := (.conflictDup 0 4 7 9)
theorem t163478_ok : checkTreeNode 11 72 12 [1,3,6,8,0,5,0,7,11,2] [] [] t163478 = true := by
  decide +kernel
def t163477 : CertTree := (.conflictDup 0 4 6 8)
theorem t163477_ok : checkTreeNode 11 72 12 [1,3,6,8,0,5,11,7,0,2] [] [] t163477 = true := by
  decide +kernel
def t163476 : CertTree := (.branch false t192640 [(6,t192641),(8,t192642)])
theorem t163476_ok : checkTreeNode 11 72 12 [1,3,6,8,11,5,0,7,0,2] [] [] t163476 = true := by
  dsimp only [t163476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192640_ok,t192641_ok,t192642_ok]
  decide +kernel
def t163475 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t163475_ok : checkTreeNode 11 72 12 [1,3,6,8,0,5,0,7,0,2] [11] [] t163475 = true := by
  decide +kernel
def t163474 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t163474_ok : checkTreeNode 11 72 12 [1,3,6,0,0,5,7,8,11,2] [] [] t163474 = true := by
  decide +kernel
def t163473 : CertTree := (.advance 5 7 t192639)
theorem t163473_ok : checkTreeNode 11 72 12 [1,3,6,0,11,5,7,8,0,2] [] [] t163473 = true := by
  dsimp only [t163473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192639_ok]
  decide +kernel
def t163472 : CertTree := (.conflictDup 1 4 5 8)
theorem t163472_ok : checkTreeNode 11 72 12 [1,3,6,11,0,5,7,8,0,2] [] [] t163472 = true := by
  decide +kernel
def t163471 : CertTree := (.dual 8 [(1,p 0x2a525029271e68a41842082102),(1,p 0x29291a2108)] [])
theorem t163471_ok : checkTreeNode 11 72 12 [1,3,6,0,0,5,7,8,0,2] [11] [] t163471 = true := by
  decide +kernel
def t163470 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t163470_ok : checkTreeNode 11 72 12 [1,3,6,0,7,5,0,8,11,2] [] [] t163470 = true := by
  decide +kernel
def t163469 : CertTree := (.advance 4 6 t192638)
theorem t163469_ok : checkTreeNode 11 72 12 [1,3,6,0,7,5,11,8,0,2] [] [] t163469 = true := by
  dsimp only [t163469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192638_ok]
  decide +kernel
def t163468 : CertTree := (.advance 4 6 t192637)
theorem t163468_ok : checkTreeNode 11 72 12 [1,3,6,11,7,5,0,8,0,2] [] [] t163468 = true := by
  dsimp only [t163468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192637_ok]
  decide +kernel
def t163467 : CertTree := (.dual 2 [(1,p 0x14948739c2108)] [])
theorem t163467_ok : checkTreeNode 11 72 12 [1,3,6,0,7,5,0,8,0,2] [11] [] t163467 = true := by
  decide +kernel
def t163466 : CertTree := (.conflictDup 2 4 8 10)
theorem t163466_ok : checkTreeNode 11 72 12 [1,3,6,7,0,5,0,8,11,2] [] [] t163466 = true := by
  decide +kernel
def t163465 : CertTree := (.conflictDup 1 4 5 7)
theorem t163465_ok : checkTreeNode 11 72 12 [1,3,6,7,0,5,11,8,0,2] [] [] t163465 = true := by
  decide +kernel
def t163464 : CertTree := (.conflictDup 1 4 4 6)
theorem t163464_ok : checkTreeNode 11 72 12 [1,3,6,7,11,5,0,8,0,2] [] [] t163464 = true := by
  decide +kernel
def t163463 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t163463_ok : checkTreeNode 11 72 12 [1,3,6,7,0,5,0,8,0,2] [11] [] t163463 = true := by
  decide +kernel
def t126936 : CertTree := (.branch false t163483 [(3,t163484),(4,t163485),(8,t163486)])
theorem t126936_ok : checkTreeNode 11 72 11 [1,3,6,0,0,5,8,7,0,2] [] [] t126936 = true := by
  dsimp only [t126936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163483_ok,t163484_ok,t163485_ok,t163486_ok]
  decide +kernel
def t126935 : CertTree := (.branch false t163479 [(3,t163480),(6,t163481),(8,t163482)])
theorem t126935_ok : checkTreeNode 11 72 11 [1,3,6,0,8,5,0,7,0,2] [] [] t126935 = true := by
  dsimp only [t126935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163479_ok,t163480_ok,t163481_ok,t163482_ok]
  decide +kernel
def t126934 : CertTree := (.branch false t163475 [(4,t163476),(6,t163477),(8,t163478)])
theorem t126934_ok : checkTreeNode 11 72 11 [1,3,6,8,0,5,0,7,0,2] [] [] t126934 = true := by
  dsimp only [t126934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163475_ok,t163476_ok,t163477_ok,t163478_ok]
  decide +kernel
def t126933 : CertTree := (.branch false t163471 [(3,t163472),(4,t163473),(8,t163474)])
theorem t126933_ok : checkTreeNode 11 72 11 [1,3,6,0,0,5,7,8,0,2] [] [] t126933 = true := by
  dsimp only [t126933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163471_ok,t163472_ok,t163473_ok,t163474_ok]
  decide +kernel
def t126932 : CertTree := (.branch false t163467 [(3,t163468),(6,t163469),(8,t163470)])
theorem t126932_ok : checkTreeNode 11 72 11 [1,3,6,0,7,5,0,8,0,2] [] [] t126932 = true := by
  dsimp only [t126932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163467_ok,t163468_ok,t163469_ok,t163470_ok]
  decide +kernel
def t126931 : CertTree := (.branch false t163463 [(4,t163464),(6,t163465),(8,t163466)])
theorem t126931_ok : checkTreeNode 11 72 11 [1,3,6,7,0,5,0,8,0,2] [] [] t126931 = true := by
  dsimp only [t126931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163463_ok,t163464_ok,t163465_ok,t163466_ok]
  decide +kernel
def t87716 : CertTree := (.advance 0 3 t126936)
theorem t87716_ok : checkTreeNode 11 72 10 [1,3,6,0,0,5,8,7,0,2] [] [] t87716 = true := by
  dsimp only [t87716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126936_ok]
  decide +kernel
def t87715 : CertTree := (.advance 0 3 t126935)
theorem t87715_ok : checkTreeNode 11 72 10 [1,3,6,0,8,5,0,7,0,2] [] [] t87715 = true := by
  dsimp only [t87715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126935_ok]
  decide +kernel
def t87714 : CertTree := (.advance 0 3 t126934)
theorem t87714_ok : checkTreeNode 11 72 10 [1,3,6,8,0,5,0,7,0,2] [] [] t87714 = true := by
  dsimp only [t87714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126934_ok]
  decide +kernel
def t87713 : CertTree := (.advance 0 3 t126933)
theorem t87713_ok : checkTreeNode 11 72 10 [1,3,6,0,0,5,7,8,0,2] [] [] t87713 = true := by
  dsimp only [t87713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126933_ok]
  decide +kernel
def t87712 : CertTree := (.advance 0 3 t126932)
theorem t87712_ok : checkTreeNode 11 72 10 [1,3,6,0,7,5,0,8,0,2] [] [] t87712 = true := by
  dsimp only [t87712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126932_ok]
  decide +kernel
def t87711 : CertTree := (.advance 0 3 t126931)
theorem t87711_ok : checkTreeNode 11 72 10 [1,3,6,7,0,5,0,8,0,2] [] [] t87711 = true := by
  dsimp only [t87711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126931_ok]
  decide +kernel
def t52644 : CertTree := (.conflictDup 0 3 8 10)
theorem t52644_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,0,7,8,2] [] [] t52644 = true := by
  decide +kernel
def t52643 : CertTree := (.advance 1 3 t87716)
theorem t52643_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,8,7,0,2] [] [] t52643 = true := by
  dsimp only [t52643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87716_ok]
  decide +kernel
def t52642 : CertTree := (.advance 1 3 t87715)
theorem t52642_ok : checkTreeNode 11 72 9 [1,3,6,0,8,5,0,7,0,2] [] [] t52642 = true := by
  dsimp only [t52642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87715_ok]
  decide +kernel
def t52641 : CertTree := (.advance 1 3 t87714)
theorem t52641_ok : checkTreeNode 11 72 9 [1,3,6,8,0,5,0,7,0,2] [] [] t52641 = true := by
  dsimp only [t52641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87714_ok]
  decide +kernel
def t52640 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t52640_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,0,7,0,2] [8] [] t52640 = true := by
  decide +kernel
def t52639 : CertTree := (.conflictDup 0 3 8 10)
theorem t52639_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,7,0,8,2] [] [] t52639 = true := by
  decide +kernel
def t52638 : CertTree := (.advance 1 3 t87713)
theorem t52638_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,7,8,0,2] [] [] t52638 = true := by
  dsimp only [t52638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87713_ok]
  decide +kernel
def t52637 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t52637_ok : checkTreeNode 11 72 9 [1,3,6,0,8,5,7,0,0,2] [] [] t52637 = true := by
  decide +kernel
def t52636 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t52636_ok : checkTreeNode 11 72 9 [1,3,6,8,0,5,7,0,0,2] [] [] t52636 = true := by
  decide +kernel
def t52635 : CertTree := (.dual 8 [(1,p 0xaaa520e21061e68a41842082102),(1,p 0x1521081a2108)] [])
theorem t52635_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,7,0,0,2] [8] [] t52635 = true := by
  decide +kernel
def t52634 : CertTree := (.conflictDup 0 3 8 10)
theorem t52634_ok : checkTreeNode 11 72 9 [1,3,6,0,7,5,0,0,8,2] [] [] t52634 = true := by
  decide +kernel
def t52633 : CertTree := (.advance 1 3 t87712)
theorem t52633_ok : checkTreeNode 11 72 9 [1,3,6,0,7,5,0,8,0,2] [] [] t52633 = true := by
  dsimp only [t52633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87712_ok]
  decide +kernel
def t52632 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t52632_ok : checkTreeNode 11 72 9 [1,3,6,0,7,5,8,0,0,2] [] [] t52632 = true := by
  decide +kernel
def t52631 : CertTree := (.dual 5000 [(341,p 0xaaaa90730839439c8),(227,p 0x55544739839ca),(1023,p 0xaa239ce)] [])
theorem t52631_ok : checkTreeNode 11 72 9 [1,3,6,8,7,5,0,0,0,2] [] [] t52631 = true := by
  decide +kernel
def t52630 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t52630_ok : checkTreeNode 11 72 9 [1,3,6,0,7,5,0,0,0,2] [8] [] t52630 = true := by
  decide +kernel
def t52629 : CertTree := (.conflictDup 0 3 8 10)
theorem t52629_ok : checkTreeNode 11 72 9 [1,3,6,7,0,5,0,0,8,2] [] [] t52629 = true := by
  decide +kernel
def t52628 : CertTree := (.advance 1 3 t87711)
theorem t52628_ok : checkTreeNode 11 72 9 [1,3,6,7,0,5,0,8,0,2] [] [] t52628 = true := by
  dsimp only [t52628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87711_ok]
  decide +kernel
def t52627 : CertTree := (.conflictDup 2 4 5 7)
theorem t52627_ok : checkTreeNode 11 72 9 [1,3,6,7,0,5,8,0,0,2] [] [] t52627 = true := by
  decide +kernel
def t52626 : CertTree := (.conflictDup 2 4 4 6)
theorem t52626_ok : checkTreeNode 11 72 9 [1,3,6,7,8,5,0,0,0,2] [] [] t52626 = true := by
  decide +kernel
def t52625 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t52625_ok : checkTreeNode 11 72 9 [1,3,6,7,0,5,0,0,0,2] [8] [] t52625 = true := by
  decide +kernel
def t26951 : CertTree := (.conflictDup 1 3 8 10)
theorem t26951_ok : checkTreeNode 11 72 8 [1,3,6,0,0,5,0,0,7,2] [] [] t26951 = true := by
  decide +kernel
def t26950 : CertTree := (.branch false t52640 [(3,t52641),(4,t52642),(6,t52643),(8,t52644)])
theorem t26950_ok : checkTreeNode 11 72 8 [1,3,6,0,0,5,0,7,0,2] [] [] t26950 = true := by
  dsimp only [t26950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52640_ok,t52641_ok,t52642_ok,t52643_ok,t52644_ok]
  decide +kernel
def t26949 : CertTree := (.branch false t52635 [(3,t52636),(4,t52637),(7,t52638),(8,t52639)])
theorem t26949_ok : checkTreeNode 11 72 8 [1,3,6,0,0,5,7,0,0,2] [] [] t26949 = true := by
  dsimp only [t26949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52635_ok,t52636_ok,t52637_ok,t52638_ok,t52639_ok]
  decide +kernel
def t26948 : CertTree := (.branch false t52630 [(3,t52631),(6,t52632),(7,t52633),(8,t52634)])
theorem t26948_ok : checkTreeNode 11 72 8 [1,3,6,0,7,5,0,0,0,2] [] [] t26948 = true := by
  dsimp only [t26948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52630_ok,t52631_ok,t52632_ok,t52633_ok,t52634_ok]
  decide +kernel
def t26947 : CertTree := (.branch false t52625 [(4,t52626),(6,t52627),(7,t52628),(8,t52629)])
theorem t26947_ok : checkTreeNode 11 72 8 [1,3,6,7,0,5,0,0,0,2] [] [] t26947 = true := by
  dsimp only [t26947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52625_ok,t52626_ok,t52627_ok,t52628_ok,t52629_ok]
  decide +kernel
def t26946 : CertTree := (.dual 8 [(1,p 0x1555520e61e68a41842082102),(1,p 0x5511ce71a2108)] [])
theorem t26946_ok : checkTreeNode 11 72 8 [1,3,6,0,0,5,0,0,0,2] [7] [] t26946 = true := by
  decide +kernel
def t11081 : CertTree := (.branch false t26946 [(3,t26947),(4,t26948),(6,t26949),(7,t26950),(8,t26951)])
theorem t11081_ok : checkTreeNode 11 72 7 [1,3,6,0,0,5,0,0,0,2] [] [] t11081 = true := by
  dsimp only [t11081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26946_ok,t26947_ok,t26948_ok,t26949_ok,t26950_ok,t26951_ok]
  decide +kernel
end Pure11L72
