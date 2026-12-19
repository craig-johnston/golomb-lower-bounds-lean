import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229470 : CertTree := (.conflictDup 1 6 6 10)
theorem t229470_ok : checkTreeNode 11 72 17 [6,1,16,4,9,2,10,14,5,3] [] [] t229470 = true := by
  decide +kernel
def t229469 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229469_ok : checkTreeNode 11 72 17 [6,1,0,4,9,2,10,14,5,3] [16] [] t229469 = true := by
  decide +kernel
def t227633 : CertTree := (.branch false t229469 [(2,t229470)])
theorem t227633_ok : checkTreeNode 11 72 16 [6,1,0,4,9,2,10,14,5,3] [] [] t227633 = true := by
  dsimp only [t227633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229469_ok,t229470_ok]
  decide +kernel
def t227632 : CertTree := (.conflictDup 0 3 7 9)
theorem t227632_ok : checkTreeNode 11 72 16 [5,1,15,4,10,2,7,13,8,3] [] [] t227632 = true := by
  decide +kernel
def t227631 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227631_ok : checkTreeNode 11 72 16 [5,1,0,4,10,2,7,13,8,3] [15] [] t227631 = true := by
  decide +kernel
def t224202 : CertTree := (.advance 3 6 t227633)
theorem t224202_ok : checkTreeNode 11 72 15 [6,1,0,4,9,2,10,14,5,3] [] [] t224202 = true := by
  dsimp only [t224202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227633_ok]
  decide +kernel
def t224201 : CertTree := (.conflictDup 0 3 4 7)
theorem t224201_ok : checkTreeNode 11 72 15 [6,1,14,4,9,2,10,0,5,3] [] [] t224201 = true := by
  decide +kernel
def t224200 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224200_ok : checkTreeNode 11 72 15 [6,1,0,4,9,2,10,0,5,3] [14] [] t224200 = true := by
  decide +kernel
def t224199 : CertTree := (.branch false t227631 [(2,t227632)])
theorem t224199_ok : checkTreeNode 11 72 15 [5,1,0,4,10,2,7,13,8,3] [] [] t224199 = true := by
  dsimp only [t224199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227631_ok,t227632_ok]
  decide +kernel
def t216184 : CertTree := (.conflictDup 0 3 6 8)
theorem t216184_ok : checkTreeNode 11 72 14 [7,1,10,0,4,2,13,5,9,3] [] [] t216184 = true := by
  decide +kernel
def t216183 : CertTree := (.conflictDup 3 5 7 10)
theorem t216183_ok : checkTreeNode 11 72 14 [7,1,10,13,4,2,0,5,9,3] [] [] t216183 = true := by
  decide +kernel
def t216182 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t216182_ok : checkTreeNode 11 72 14 [7,1,10,0,4,2,0,5,9,3] [13] [] t216182 = true := by
  decide +kernel
def t216181 : CertTree := (.conflictDup 4 7 7 10)
theorem t216181_ok : checkTreeNode 11 72 14 [6,1,0,4,10,2,9,13,5,3] [] [] t216181 = true := by
  decide +kernel
def t216180 : CertTree := (.conflictDup 1 3 3 5)
theorem t216180_ok : checkTreeNode 11 72 14 [6,1,13,4,10,2,9,0,5,3] [] [] t216180 = true := by
  decide +kernel
def t216179 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216179_ok : checkTreeNode 11 72 14 [6,1,0,4,10,2,9,0,5,3] [13] [] t216179 = true := by
  decide +kernel
def t216178 : CertTree := (.branch false t224200 [(2,t224201),(7,t224202)])
theorem t216178_ok : checkTreeNode 11 72 14 [6,1,0,4,9,2,10,0,5,3] [] [] t216178 = true := by
  dsimp only [t216178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224200_ok,t224201_ok,t224202_ok]
  decide +kernel
def t216177 : CertTree := (.advance 3 5 t224199)
theorem t216177_ok : checkTreeNode 11 72 14 [5,1,0,4,10,2,7,13,8,3] [] [] t216177 = true := by
  dsimp only [t216177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224199_ok]
  decide +kernel
def t216176 : CertTree := (.conflictDup 0 3 4 7)
theorem t216176_ok : checkTreeNode 11 72 14 [5,1,13,4,10,2,7,0,8,3] [] [] t216176 = true := by
  decide +kernel
def t216175 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216175_ok : checkTreeNode 11 72 14 [5,1,0,4,10,2,7,0,8,3] [13] [] t216175 = true := by
  decide +kernel
def t199755 : CertTree := (.branch false t216182 [(3,t216183),(6,t216184)])
theorem t199755_ok : checkTreeNode 11 72 13 [7,1,10,0,4,2,0,5,9,3] [] [] t199755 = true := by
  dsimp only [t199755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216182_ok,t216183_ok,t216184_ok]
  decide +kernel
def t199754 : CertTree := (.conflictDup 3 6 7 10)
theorem t199754_ok : checkTreeNode 11 72 13 [6,1,0,4,12,2,9,10,5,3] [] [] t199754 = true := by
  decide +kernel
def t199753 : CertTree := (.conflictDup 0 3 6 8)
theorem t199753_ok : checkTreeNode 11 72 13 [6,1,12,4,0,2,9,10,5,3] [] [] t199753 = true := by
  decide +kernel
def t199752 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199752_ok : checkTreeNode 11 72 13 [6,1,0,4,0,2,9,10,5,3] [12] [] t199752 = true := by
  decide +kernel
def t199751 : CertTree := (.branch false t216179 [(2,t216180),(7,t216181)])
theorem t199751_ok : checkTreeNode 11 72 13 [6,1,0,4,10,2,9,0,5,3] [] [] t199751 = true := by
  dsimp only [t199751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216179_ok,t216180_ok,t216181_ok]
  decide +kernel
def t199750 : CertTree := (.advance 3 5 t216178)
theorem t199750_ok : checkTreeNode 11 72 13 [6,1,0,4,9,2,10,0,5,3] [] [] t199750 = true := by
  dsimp only [t199750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216178_ok]
  decide +kernel
def t199749 : CertTree := (.conflictDup 3 6 7 10)
theorem t199749_ok : checkTreeNode 11 72 13 [5,1,0,4,12,2,9,8,7,3] [] [] t199749 = true := by
  decide +kernel
def t199748 : CertTree := (.conflictDup 0 3 7 10)
theorem t199748_ok : checkTreeNode 11 72 13 [5,1,12,4,0,2,9,8,7,3] [] [] t199748 = true := by
  decide +kernel
def t199747 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199747_ok : checkTreeNode 11 72 13 [5,1,0,4,0,2,9,8,7,3] [12] [] t199747 = true := by
  decide +kernel
def t199746 : CertTree := (.conflictDup 4 7 7 10)
theorem t199746_ok : checkTreeNode 11 72 13 [5,1,0,4,12,2,7,10,8,3] [] [] t199746 = true := by
  decide +kernel
def t199745 : CertTree := (.conflictDup 0 3 7 9)
theorem t199745_ok : checkTreeNode 11 72 13 [5,1,12,4,0,2,7,10,8,3] [] [] t199745 = true := by
  decide +kernel
def t199744 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199744_ok : checkTreeNode 11 72 13 [5,1,0,4,0,2,7,10,8,3] [12] [] t199744 = true := by
  decide +kernel
def t199743 : CertTree := (.branch false t216175 [(2,t216176),(7,t216177)])
theorem t199743_ok : checkTreeNode 11 72 13 [5,1,0,4,10,2,7,0,8,3] [] [] t199743 = true := by
  dsimp only [t199743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216175_ok,t216176_ok,t216177_ok]
  decide +kernel
def t172538 : CertTree := (.advance 8 10 t199755)
theorem t172538_ok : checkTreeNode 11 72 12 [7,1,10,0,4,2,0,5,9,3] [] [] t172538 = true := by
  dsimp only [t172538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199755_ok]
  decide +kernel
def t172537 : CertTree := (.conflictDup 3 6 7 10)
theorem t172537_ok : checkTreeNode 11 72 12 [6,1,0,4,11,2,10,9,5,3] [] [] t172537 = true := by
  decide +kernel
def t172536 : CertTree := (.conflictDup 1 3 5 7)
theorem t172536_ok : checkTreeNode 11 72 12 [6,1,11,4,0,2,10,9,5,3] [] [] t172536 = true := by
  decide +kernel
def t172535 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172535_ok : checkTreeNode 11 72 12 [6,1,0,4,0,2,10,9,5,3] [11] [] t172535 = true := by
  decide +kernel
def t172534 : CertTree := (.branch false t199752 [(2,t199753),(4,t199754)])
theorem t172534_ok : checkTreeNode 11 72 12 [6,1,0,4,0,2,9,10,5,3] [] [] t172534 = true := by
  dsimp only [t172534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199752_ok,t199753_ok,t199754_ok]
  decide +kernel
def t172533 : CertTree := (.advance 4 6 t199751)
theorem t172533_ok : checkTreeNode 11 72 12 [6,1,0,4,10,2,9,0,5,3] [] [] t172533 = true := by
  dsimp only [t172533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199751_ok]
  decide +kernel
def t172532 : CertTree := (.advance 5 7 t199750)
theorem t172532_ok : checkTreeNode 11 72 12 [6,1,0,4,9,2,10,0,5,3] [] [] t172532 = true := by
  dsimp only [t172532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199750_ok]
  decide +kernel
def t172531 : CertTree := (.branch false t199747 [(2,t199748),(4,t199749)])
theorem t172531_ok : checkTreeNode 11 72 12 [5,1,0,4,0,2,9,8,7,3] [] [] t172531 = true := by
  dsimp only [t172531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199747_ok,t199748_ok,t199749_ok]
  decide +kernel
def t172530 : CertTree := (.branch false t199744 [(2,t199745),(4,t199746)])
theorem t172530_ok : checkTreeNode 11 72 12 [5,1,0,4,0,2,7,10,8,3] [] [] t172530 = true := by
  dsimp only [t172530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199744_ok,t199745_ok,t199746_ok]
  decide +kernel
def t172529 : CertTree := (.advance 4 6 t199743)
theorem t172529_ok : checkTreeNode 11 72 12 [5,1,0,4,10,2,7,0,8,3] [] [] t172529 = true := by
  dsimp only [t172529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199743_ok]
  decide +kernel
def t137447 : CertTree := (.conflictDup 5 7 8 10)
theorem t137447_ok : checkTreeNode 11 72 11 [7,1,0,0,4,2,10,5,9,3] [] [] t137447 = true := by
  decide +kernel
def t137446 : CertTree := (.conflictDup 3 5 7 9)
theorem t137446_ok : checkTreeNode 11 72 11 [7,1,0,10,4,2,0,5,9,3] [] [] t137446 = true := by
  decide +kernel
def t137445 : CertTree := (.advance 1 3 t172538)
theorem t137445_ok : checkTreeNode 11 72 11 [7,1,10,0,4,2,0,5,9,3] [] [] t137445 = true := by
  dsimp only [t137445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172538_ok]
  decide +kernel
def t137444 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137444_ok : checkTreeNode 11 72 11 [7,1,0,0,4,2,0,5,9,3] [10] [] t137444 = true := by
  decide +kernel
def t137443 : CertTree := (.branch false t172535 [(2,t172536),(4,t172537)])
theorem t137443_ok : checkTreeNode 11 72 11 [6,1,0,4,0,2,10,9,5,3] [] [] t137443 = true := by
  dsimp only [t137443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172535_ok,t172536_ok,t172537_ok]
  decide +kernel
def t137442 : CertTree := (.conflictDup 3 5 7 9)
theorem t137442_ok : checkTreeNode 11 72 11 [6,1,0,4,10,2,0,9,5,3] [] [] t137442 = true := by
  decide +kernel
def t137441 : CertTree := (.conflictDup 0 3 7 10)
theorem t137441_ok : checkTreeNode 11 72 11 [6,1,10,4,0,2,0,9,5,3] [] [] t137441 = true := by
  decide +kernel
def t137440 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137440_ok : checkTreeNode 11 72 11 [6,1,0,4,0,2,0,9,5,3] [10] [] t137440 = true := by
  decide +kernel
def t137439 : CertTree := (.advance 5 7 t172534)
theorem t137439_ok : checkTreeNode 11 72 11 [6,1,0,4,0,2,9,10,5,3] [] [] t137439 = true := by
  dsimp only [t137439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172534_ok]
  decide +kernel
def t137438 : CertTree := (.advance 5 7 t172533)
theorem t137438_ok : checkTreeNode 11 72 11 [6,1,0,4,10,2,9,0,5,3] [] [] t137438 = true := by
  dsimp only [t137438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172533_ok]
  decide +kernel
def t137437 : CertTree := (.conflictDup 1 3 5 7)
theorem t137437_ok : checkTreeNode 11 72 11 [6,1,10,4,0,2,9,0,5,3] [] [] t137437 = true := by
  decide +kernel
def t137436 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137436_ok : checkTreeNode 11 72 11 [6,1,0,4,0,2,9,0,5,3] [10] [] t137436 = true := by
  decide +kernel
def t137435 : CertTree := (.conflictDup 3 6 7 9)
theorem t137435_ok : checkTreeNode 11 72 11 [6,1,0,4,9,2,0,10,5,3] [] [] t137435 = true := by
  decide +kernel
def t137434 : CertTree := (.advance 4 6 t172532)
theorem t137434_ok : checkTreeNode 11 72 11 [6,1,0,4,9,2,10,0,5,3] [] [] t137434 = true := by
  dsimp only [t137434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172532_ok]
  decide +kernel
def t137433 : CertTree := (.conflictDup 1 3 4 6)
theorem t137433_ok : checkTreeNode 11 72 11 [6,1,10,4,9,2,0,0,5,3] [] [] t137433 = true := by
  decide +kernel
def t137432 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137432_ok : checkTreeNode 11 72 11 [6,1,0,4,9,2,0,0,5,3] [10] [] t137432 = true := by
  decide +kernel
def t137431 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t137431_ok : checkTreeNode 11 72 11 [7,1,0,4,0,2,10,5,6,3] [] [] t137431 = true := by
  decide +kernel
def t137430 : CertTree := (.conflictDup 3 5 7 10)
theorem t137430_ok : checkTreeNode 11 72 11 [7,1,0,4,10,2,0,5,6,3] [] [] t137430 = true := by
  decide +kernel
def t137429 : CertTree := (.conflictDup 2 4 7 10)
theorem t137429_ok : checkTreeNode 11 72 11 [7,1,10,4,0,2,0,5,6,3] [] [] t137429 = true := by
  decide +kernel
def t137428 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137428_ok : checkTreeNode 11 72 11 [7,1,0,4,0,2,0,5,6,3] [10] [] t137428 = true := by
  decide +kernel
def t137427 : CertTree := (.advance 5 7 t172531)
theorem t137427_ok : checkTreeNode 11 72 11 [5,1,0,4,0,2,9,8,7,3] [] [] t137427 = true := by
  dsimp only [t137427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172531_ok]
  decide +kernel
def t137426 : CertTree := (.advance 8 10 t172530)
theorem t137426_ok : checkTreeNode 11 72 11 [5,1,0,4,0,2,7,10,8,3] [] [] t137426 = true := by
  dsimp only [t137426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172530_ok]
  decide +kernel
def t137425 : CertTree := (.advance 8 10 t172529)
theorem t137425_ok : checkTreeNode 11 72 11 [5,1,0,4,10,2,7,0,8,3] [] [] t137425 = true := by
  dsimp only [t137425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172529_ok]
  decide +kernel
def t137424 : CertTree := (.conflictDup 1 3 8 10)
theorem t137424_ok : checkTreeNode 11 72 11 [5,1,10,4,0,2,7,0,8,3] [] [] t137424 = true := by
  decide +kernel
def t137423 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137423_ok : checkTreeNode 11 72 11 [5,1,0,4,0,2,7,0,8,3] [10] [] t137423 = true := by
  decide +kernel
def t137422 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t137422_ok : checkTreeNode 11 72 11 [5,1,0,4,0,2,7,8,10,3] [] [] t137422 = true := by
  decide +kernel
def t137421 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t137421_ok : checkTreeNode 11 72 11 [5,1,0,4,10,2,7,8,0,3] [] [] t137421 = true := by
  decide +kernel
def t137420 : CertTree := (.conflictDup 1 4 6 8)
theorem t137420_ok : checkTreeNode 11 72 11 [5,1,10,4,0,2,7,8,0,3] [] [] t137420 = true := by
  decide +kernel
def t137419 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137419_ok : checkTreeNode 11 72 11 [5,1,0,4,0,2,7,8,0,3] [10] [] t137419 = true := by
  decide +kernel
def t98588 : CertTree := (.branch false t137444 [(2,t137445),(3,t137446),(6,t137447)])
theorem t98588_ok : checkTreeNode 11 72 10 [7,1,0,0,4,2,0,5,9,3] [] [] t98588 = true := by
  dsimp only [t98588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137444_ok,t137445_ok,t137446_ok,t137447_ok]
  decide +kernel
def t98587 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t98587_ok : checkTreeNode 11 72 10 [7,1,0,0,4,2,9,5,0,3] [] [] t98587 = true := by
  decide +kernel
def t98586 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t98586_ok : checkTreeNode 11 72 10 [7,1,0,9,4,2,0,5,0,3] [] [] t98586 = true := by
  decide +kernel
def t98585 : CertTree := (.dual 9997 [(714,p 0x54a4a0a94730a39488c41862083102),(2857,p 0x4a52)] [])
theorem t98585_ok : checkTreeNode 11 72 10 [7,1,9,0,4,2,0,5,0,3] [] [] t98585 = true := by
  decide +kernel
def t98584 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t98584_ok : checkTreeNode 11 72 10 [7,1,0,0,4,2,0,5,0,3] [9] [] t98584 = true := by
  decide +kernel
def t98583 : CertTree := (.branch false t137440 [(2,t137441),(4,t137442),(6,t137443)])
theorem t98583_ok : checkTreeNode 11 72 10 [6,1,0,4,0,2,0,9,5,3] [] [] t98583 = true := by
  dsimp only [t98583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137440_ok,t137441_ok,t137442_ok,t137443_ok]
  decide +kernel
def t98582 : CertTree := (.branch false t137436 [(2,t137437),(4,t137438),(7,t137439)])
theorem t98582_ok : checkTreeNode 11 72 10 [6,1,0,4,0,2,9,0,5,3] [] [] t98582 = true := by
  dsimp only [t98582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137436_ok,t137437_ok,t137438_ok,t137439_ok]
  decide +kernel
def t98581 : CertTree := (.branch false t137432 [(2,t137433),(6,t137434),(7,t137435)])
theorem t98581_ok : checkTreeNode 11 72 10 [6,1,0,4,9,2,0,0,5,3] [] [] t98581 = true := by
  dsimp only [t98581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137432_ok,t137433_ok,t137434_ok,t137435_ok]
  decide +kernel
def t98580 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t98580_ok : checkTreeNode 11 72 10 [6,1,9,4,0,2,0,0,5,3] [] [] t98580 = true := by
  decide +kernel
def t98579 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98579_ok : checkTreeNode 11 72 10 [6,1,0,4,0,2,0,0,5,3] [9] [] t98579 = true := by
  decide +kernel
def t98578 : CertTree := (.branch false t137428 [(2,t137429),(4,t137430),(6,t137431)])
theorem t98578_ok : checkTreeNode 11 72 10 [7,1,0,4,0,2,0,5,6,3] [] [] t98578 = true := by
  dsimp only [t98578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137428_ok,t137429_ok,t137430_ok,t137431_ok]
  decide +kernel
def t98577 : CertTree := (.conflictDup 5 7 8 10)
theorem t98577_ok : checkTreeNode 11 72 10 [6,1,0,4,0,2,9,5,8,3] [] [] t98577 = true := by
  decide +kernel
def t98576 : CertTree := (.conflictDup 4 6 8 10)
theorem t98576_ok : checkTreeNode 11 72 10 [6,1,0,4,9,2,0,5,8,3] [] [] t98576 = true := by
  decide +kernel
def t98575 : CertTree := (.conflictDup 0 3 7 10)
theorem t98575_ok : checkTreeNode 11 72 10 [6,1,9,4,0,2,0,5,8,3] [] [] t98575 = true := by
  decide +kernel
def t98574 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98574_ok : checkTreeNode 11 72 10 [6,1,0,4,0,2,0,5,8,3] [9] [] t98574 = true := by
  decide +kernel
def t98573 : CertTree := (.conflictDup 3 5 8 10)
theorem t98573_ok : checkTreeNode 11 72 10 [6,1,0,4,8,2,0,5,9,3] [] [] t98573 = true := by
  decide +kernel
def t98572 : CertTree := (.conflictDup 3 6 6 8)
theorem t98572_ok : checkTreeNode 11 72 10 [6,1,0,4,8,2,9,5,0,3] [] [] t98572 = true := by
  decide +kernel
def t98571 : CertTree := (.conflictDup 1 3 4 6)
theorem t98571_ok : checkTreeNode 11 72 10 [6,1,9,4,8,2,0,5,0,3] [] [] t98571 = true := by
  decide +kernel
def t98570 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98570_ok : checkTreeNode 11 72 10 [6,1,0,4,8,2,0,5,0,3] [9] [] t98570 = true := by
  decide +kernel
def t98569 : CertTree := (.advance 8 10 t137427)
theorem t98569_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,9,8,7,3] [] [] t98569 = true := by
  dsimp only [t98569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137427_ok]
  decide +kernel
def t98568 : CertTree := (.conflictDup 3 6 7 9)
theorem t98568_ok : checkTreeNode 11 72 10 [5,1,0,4,9,2,0,8,7,3] [] [] t98568 = true := by
  decide +kernel
def t98567 : CertTree := (.conflictDup 1 3 8 10)
theorem t98567_ok : checkTreeNode 11 72 10 [5,1,9,4,0,2,0,8,7,3] [] [] t98567 = true := by
  decide +kernel
def t98566 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98566_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,0,8,7,3] [9] [] t98566 = true := by
  decide +kernel
def t98565 : CertTree := (.conflictDup 5 7 8 10)
theorem t98565_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,9,7,8,3] [] [] t98565 = true := by
  decide +kernel
def t98564 : CertTree := (.conflictDup 4 6 8 10)
theorem t98564_ok : checkTreeNode 11 72 10 [5,1,0,4,9,2,0,7,8,3] [] [] t98564 = true := by
  decide +kernel
def t98563 : CertTree := (.conflictDup 0 3 7 9)
theorem t98563_ok : checkTreeNode 11 72 10 [5,1,9,4,0,2,0,7,8,3] [] [] t98563 = true := by
  decide +kernel
def t98562 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98562_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,0,7,8,3] [9] [] t98562 = true := by
  decide +kernel
def t98561 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98561_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,8,7,9,3] [] [] t98561 = true := by
  decide +kernel
def t98560 : CertTree := (.conflictDup 3 6 6 8)
theorem t98560_ok : checkTreeNode 11 72 10 [5,1,0,4,9,2,8,7,0,3] [] [] t98560 = true := by
  decide +kernel
def t98559 : CertTree := (.conflictDup 0 3 6 8)
theorem t98559_ok : checkTreeNode 11 72 10 [5,1,9,4,0,2,8,7,0,3] [] [] t98559 = true := by
  decide +kernel
def t98558 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98558_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,8,7,0,3] [9] [] t98558 = true := by
  decide +kernel
def t98557 : CertTree := (.conflictDup 3 5 8 10)
theorem t98557_ok : checkTreeNode 11 72 10 [5,1,0,4,8,2,0,7,9,3] [] [] t98557 = true := by
  decide +kernel
def t98556 : CertTree := (.dual 9996 [(714,p 0x15292814938a498524a3c718830c2),(715,p 0x4a52)] [])
theorem t98556_ok : checkTreeNode 11 72 10 [5,1,0,4,8,2,9,7,0,3] [] [] t98556 = true := by
  decide +kernel
def t98555 : CertTree := (.conflictDup 1 3 4 6)
theorem t98555_ok : checkTreeNode 11 72 10 [5,1,9,4,8,2,0,7,0,3] [] [] t98555 = true := by
  decide +kernel
def t98554 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98554_ok : checkTreeNode 11 72 10 [5,1,0,4,8,2,0,7,0,3] [9] [] t98554 = true := by
  decide +kernel
def t98553 : CertTree := (.branch false t137423 [(2,t137424),(4,t137425),(7,t137426)])
theorem t98553_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,7,0,8,3] [] [] t98553 = true := by
  dsimp only [t98553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137423_ok,t137424_ok,t137425_ok,t137426_ok]
  decide +kernel
def t98552 : CertTree := (.branch false t137419 [(2,t137420),(4,t137421),(8,t137422)])
theorem t98552_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,7,8,0,3] [] [] t98552 = true := by
  dsimp only [t98552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137419_ok,t137420_ok,t137421_ok,t137422_ok]
  decide +kernel
def t60601 : CertTree := (.branch false t98584 [(2,t98585),(3,t98586),(6,t98587),(8,t98588)])
theorem t60601_ok : checkTreeNode 11 72 9 [7,1,0,0,4,2,0,5,0,3] [] [] t60601 = true := by
  dsimp only [t60601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98584_ok,t98585_ok,t98586_ok,t98587_ok,t98588_ok]
  decide +kernel
def t60600 : CertTree := (.branch false t98579 [(2,t98580),(4,t98581),(6,t98582),(7,t98583)])
theorem t60600_ok : checkTreeNode 11 72 9 [6,1,0,4,0,2,0,0,5,3] [] [] t60600 = true := by
  dsimp only [t60600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98579_ok,t98580_ok,t98581_ok,t98582_ok,t98583_ok]
  decide +kernel
def t60599 : CertTree := (.advance 8 10 t98578)
theorem t60599_ok : checkTreeNode 11 72 9 [7,1,0,4,0,2,0,5,6,3] [] [] t60599 = true := by
  dsimp only [t60599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98578_ok]
  decide +kernel
def t60598 : CertTree := (.branch false t98574 [(2,t98575),(4,t98576),(6,t98577)])
theorem t60598_ok : checkTreeNode 11 72 9 [6,1,0,4,0,2,0,5,8,3] [] [] t60598 = true := by
  dsimp only [t60598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98574_ok,t98575_ok,t98576_ok,t98577_ok]
  decide +kernel
def t60597 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t60597_ok : checkTreeNode 11 72 9 [6,1,0,4,0,2,8,5,0,3] [] [] t60597 = true := by
  decide +kernel
def t60596 : CertTree := (.branch false t98570 [(2,t98571),(6,t98572),(8,t98573)])
theorem t60596_ok : checkTreeNode 11 72 9 [6,1,0,4,8,2,0,5,0,3] [] [] t60596 = true := by
  dsimp only [t60596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98570_ok,t98571_ok,t98572_ok,t98573_ok]
  decide +kernel
def t60595 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60595_ok : checkTreeNode 11 72 9 [6,1,8,4,0,2,0,5,0,3] [] [] t60595 = true := by
  decide +kernel
def t60594 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60594_ok : checkTreeNode 11 72 9 [6,1,0,4,0,2,0,5,0,3] [8] [] t60594 = true := by
  decide +kernel
def t60593 : CertTree := (.branch false t98566 [(2,t98567),(4,t98568),(6,t98569)])
theorem t60593_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,0,8,7,3] [] [] t60593 = true := by
  dsimp only [t60593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98566_ok,t98567_ok,t98568_ok,t98569_ok]
  decide +kernel
def t60592 : CertTree := (.conflictDup 5 7 8 10)
theorem t60592_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,8,0,7,3] [] [] t60592 = true := by
  decide +kernel
def t60591 : CertTree := (.conflictDup 4 6 8 10)
theorem t60591_ok : checkTreeNode 11 72 9 [5,1,0,4,8,2,0,0,7,3] [] [] t60591 = true := by
  decide +kernel
def t60590 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t60590_ok : checkTreeNode 11 72 9 [5,1,8,4,0,2,0,0,7,3] [] [] t60590 = true := by
  decide +kernel
def t60589 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60589_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,0,0,7,3] [8] [] t60589 = true := by
  decide +kernel
def t60588 : CertTree := (.branch false t98562 [(2,t98563),(4,t98564),(6,t98565)])
theorem t60588_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,0,7,8,3] [] [] t60588 = true := by
  dsimp only [t60588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98562_ok,t98563_ok,t98564_ok,t98565_ok]
  decide +kernel
def t60587 : CertTree := (.branch false t98558 [(2,t98559),(4,t98560),(8,t98561)])
theorem t60587_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,8,7,0,3] [] [] t60587 = true := by
  dsimp only [t60587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98558_ok,t98559_ok,t98560_ok,t98561_ok]
  decide +kernel
def t60586 : CertTree := (.branch false t98554 [(2,t98555),(6,t98556),(8,t98557)])
theorem t60586_ok : checkTreeNode 11 72 9 [5,1,0,4,8,2,0,7,0,3] [] [] t60586 = true := by
  dsimp only [t60586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98554_ok,t98555_ok,t98556_ok,t98557_ok]
  decide +kernel
def t60585 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60585_ok : checkTreeNode 11 72 9 [5,1,8,4,0,2,0,7,0,3] [] [] t60585 = true := by
  decide +kernel
def t60584 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60584_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,0,7,0,3] [8] [] t60584 = true := by
  decide +kernel
def t60583 : CertTree := (.advance 5 7 t98553)
theorem t60583_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,7,0,8,3] [] [] t60583 = true := by
  dsimp only [t60583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98553_ok]
  decide +kernel
def t60582 : CertTree := (.advance 5 7 t98552)
theorem t60582_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,7,8,0,3] [] [] t60582 = true := by
  dsimp only [t60582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98552_ok]
  decide +kernel
def t60581 : CertTree := (.dual 17 [(1,p 0x555290714830a41442083c718830c2),(1,p 0x154c841c420c1c318818c2)] [])
theorem t60581_ok : checkTreeNode 11 72 9 [5,1,0,4,8,2,7,0,0,3] [] [] t60581 = true := by
  decide +kernel
def t60580 : CertTree := (.conflictDup 1 3 5 7)
theorem t60580_ok : checkTreeNode 11 72 9 [5,1,8,4,0,2,7,0,0,3] [] [] t60580 = true := by
  decide +kernel
def t60579 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60579_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,7,0,0,3] [8] [] t60579 = true := by
  decide +kernel
def t60578 : CertTree := (.conflictDup 3 5 8 10)
theorem t60578_ok : checkTreeNode 11 72 9 [5,1,0,4,7,2,0,0,8,3] [] [] t60578 = true := by
  decide +kernel
def t60577 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t60577_ok : checkTreeNode 11 72 9 [5,1,0,4,7,2,0,8,0,3] [] [] t60577 = true := by
  decide +kernel
def t60576 : CertTree := (.dual 17 [(1,p 0x555290714830a41442083c718830c2),(1,p 0x154c841c420c1c318818c2)] [])
theorem t60576_ok : checkTreeNode 11 72 9 [5,1,0,4,7,2,8,0,0,3] [] [] t60576 = true := by
  decide +kernel
def t60575 : CertTree := (.conflictDup 1 3 4 6)
theorem t60575_ok : checkTreeNode 11 72 9 [5,1,8,4,7,2,0,0,0,3] [] [] t60575 = true := by
  decide +kernel
def t60574 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t60574_ok : checkTreeNode 11 72 9 [5,1,0,4,7,2,0,0,0,3] [8] [] t60574 = true := by
  decide +kernel
def t30921 : CertTree := (.dual 10004 [(667,p 0x2a51cc28e51e68c3109),(1333,p 0x1ce7163863105),(333,p 0x3863105)] [])
theorem t30921_ok : checkTreeNode 11 72 8 [0,1,0,0,4,2,0,7,5,3] [] [] t30921 = true := by
  decide +kernel
def t30920 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t30920_ok : checkTreeNode 11 72 8 [0,1,0,0,4,2,7,0,5,3] [] [] t30920 = true := by
  decide +kernel
def t30919 : CertTree := (.dual 9999 [(571,p 0x55528e614728739068c310d),(858,p 0x2a78e73073943863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t30919_ok : checkTreeNode 11 72 8 [0,1,0,7,4,2,0,0,5,3] [] [] t30919 = true := by
  decide +kernel
def t30918 : CertTree := (.conflictDup 1 3 8 10)
theorem t30918_ok : checkTreeNode 11 72 8 [0,1,7,0,4,2,0,0,5,3] [] [] t30918 = true := by
  decide +kernel
def t30917 : CertTree := (.conflictDup 0 2 8 10)
theorem t30917_ok : checkTreeNode 11 72 8 [7,1,0,0,4,2,0,0,5,3] [] [] t30917 = true := by
  decide +kernel
def t30916 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t30916_ok : checkTreeNode 11 72 8 [0,1,0,0,4,2,0,0,5,3] [7] [] t30916 = true := by
  decide +kernel
def t30915 : CertTree := (.dual 10004 [(667,p 0x2a51cc28e51e68c3109),(1333,p 0x1ce7163863105),(333,p 0x3863105)] [])
theorem t30915_ok : checkTreeNode 11 72 8 [0,1,0,0,4,2,0,5,7,3] [] [] t30915 = true := by
  decide +kernel
def t30914 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t30914_ok : checkTreeNode 11 72 8 [0,1,0,0,4,2,7,5,0,3] [] [] t30914 = true := by
  decide +kernel
def t30913 : CertTree := (.dual 9999 [(571,p 0xa94941528e614728739068c310d),(858,p 0x54a4a078e73073943863107),(285,p 0xa4a43863105),(286,p 0x129485),(2857,p 0x3)] [])
theorem t30913_ok : checkTreeNode 11 72 8 [0,1,0,7,4,2,0,5,0,3] [] [] t30913 = true := by
  decide +kernel
def t30912 : CertTree := (.dual 9997 [(312,p 0xa94941528e612728d18830c410d),(313,p 0xa94941528e612728d18830c4109),(312,p 0xa94941528e610728d18830c4109),(938,p 0x149485)] [])
theorem t30912_ok : checkTreeNode 11 72 8 [0,1,7,0,4,2,0,5,0,3] [] [] t30912 = true := by
  decide +kernel
def t30911 : CertTree := (.advance 0 2 t60601)
theorem t30911_ok : checkTreeNode 11 72 8 [7,1,0,0,4,2,0,5,0,3] [] [] t30911 = true := by
  dsimp only [t30911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60601_ok]
  decide +kernel
def t30910 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t30910_ok : checkTreeNode 11 72 8 [0,1,0,0,4,2,0,5,0,3] [7] [] t30910 = true := by
  decide +kernel
def t30909 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t30909_ok : checkTreeNode 11 72 8 [0,1,0,4,0,2,7,6,5,3] [] [] t30909 = true := by
  decide +kernel
def t30908 : CertTree := (.conflictDup 3 5 7 9)
theorem t30908_ok : checkTreeNode 11 72 8 [0,1,0,4,7,2,0,6,5,3] [] [] t30908 = true := by
  decide +kernel
def t30907 : CertTree := (.conflictDup 1 3 8 10)
theorem t30907_ok : checkTreeNode 11 72 8 [0,1,7,4,0,2,0,6,5,3] [] [] t30907 = true := by
  decide +kernel
def t30906 : CertTree := (.conflictDup 0 2 8 10)
theorem t30906_ok : checkTreeNode 11 72 8 [7,1,0,4,0,2,0,6,5,3] [] [] t30906 = true := by
  decide +kernel
def t30905 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30905_ok : checkTreeNode 11 72 8 [0,1,0,4,0,2,0,6,5,3] [7] [] t30905 = true := by
  decide +kernel
def t30904 : CertTree := (.advance 8 10 t60600)
theorem t30904_ok : checkTreeNode 11 72 8 [6,1,0,4,0,2,0,0,5,3] [] [] t30904 = true := by
  dsimp only [t30904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60600_ok]
  decide +kernel
def t30903 : CertTree := (.conflictDup 5 7 8 10)
theorem t30903_ok : checkTreeNode 11 72 8 [0,1,0,4,0,2,7,5,6,3] [] [] t30903 = true := by
  decide +kernel
def t30902 : CertTree := (.conflictDup 4 6 8 10)
theorem t30902_ok : checkTreeNode 11 72 8 [0,1,0,4,7,2,0,5,6,3] [] [] t30902 = true := by
  decide +kernel
def t30901 : CertTree := (.conflictDup 2 4 7 9)
theorem t30901_ok : checkTreeNode 11 72 8 [0,1,7,4,0,2,0,5,6,3] [] [] t30901 = true := by
  decide +kernel
def t30900 : CertTree := (.advance 0 2 t60599)
theorem t30900_ok : checkTreeNode 11 72 8 [7,1,0,4,0,2,0,5,6,3] [] [] t30900 = true := by
  dsimp only [t30900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60599_ok]
  decide +kernel
def t30899 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30899_ok : checkTreeNode 11 72 8 [0,1,0,4,0,2,0,5,6,3] [7] [] t30899 = true := by
  decide +kernel
def t30898 : CertTree := (.branch false t60594 [(2,t60595),(4,t60596),(6,t60597),(8,t60598)])
theorem t30898_ok : checkTreeNode 11 72 8 [6,1,0,4,0,2,0,5,0,3] [] [] t30898 = true := by
  dsimp only [t30898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60594_ok,t60595_ok,t60596_ok,t60597_ok,t60598_ok]
  decide +kernel
def t30897 : CertTree := (.branch false t60589 [(2,t60590),(4,t60591),(6,t60592),(7,t60593)])
theorem t30897_ok : checkTreeNode 11 72 8 [5,1,0,4,0,2,0,0,7,3] [] [] t30897 = true := by
  dsimp only [t30897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60589_ok,t60590_ok,t60591_ok,t60592_ok,t60593_ok]
  decide +kernel
def t30896 : CertTree := (.branch false t60584 [(2,t60585),(4,t60586),(6,t60587),(8,t60588)])
theorem t30896_ok : checkTreeNode 11 72 8 [5,1,0,4,0,2,0,7,0,3] [] [] t30896 = true := by
  dsimp only [t30896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60584_ok,t60585_ok,t60586_ok,t60587_ok,t60588_ok]
  decide +kernel
def t30895 : CertTree := (.branch false t60579 [(2,t60580),(4,t60581),(7,t60582),(8,t60583)])
theorem t30895_ok : checkTreeNode 11 72 8 [5,1,0,4,0,2,7,0,0,3] [] [] t30895 = true := by
  dsimp only [t30895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60579_ok,t60580_ok,t60581_ok,t60582_ok,t60583_ok]
  decide +kernel
def t30894 : CertTree := (.branch false t60574 [(2,t60575),(6,t60576),(7,t60577),(8,t60578)])
theorem t30894_ok : checkTreeNode 11 72 8 [5,1,0,4,7,2,0,0,0,3] [] [] t30894 = true := by
  dsimp only [t30894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60574_ok,t60575_ok,t60576_ok,t60577_ok,t60578_ok]
  decide +kernel
def t30893 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t30893_ok : checkTreeNode 11 72 8 [5,1,7,4,0,2,0,0,0,3] [] [] t30893 = true := by
  decide +kernel
def t30892 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30892_ok : checkTreeNode 11 72 8 [5,1,0,4,0,2,0,0,0,3] [7] [] t30892 = true := by
  decide +kernel
def t12873 : CertTree := (.branch false t30916 [(0,t30917),(2,t30918),(3,t30919),(6,t30920),(7,t30921)])
theorem t12873_ok : checkTreeNode 11 72 7 [0,1,0,0,4,2,0,0,5,3] [] [] t12873 = true := by
  dsimp only [t12873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30916_ok,t30917_ok,t30918_ok,t30919_ok,t30920_ok,t30921_ok]
  decide +kernel
def t12872 : CertTree := (.branch false t30910 [(0,t30911),(2,t30912),(3,t30913),(6,t30914),(8,t30915)])
theorem t12872_ok : checkTreeNode 11 72 7 [0,1,0,0,4,2,0,5,0,3] [] [] t12872 = true := by
  dsimp only [t12872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30910_ok,t30911_ok,t30912_ok,t30913_ok,t30914_ok,t30915_ok]
  decide +kernel
def t12871 : CertTree := (.branch false t30905 [(0,t30906),(2,t30907),(4,t30908),(6,t30909)])
theorem t12871_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,0,6,5,3] [] [] t12871 = true := by
  dsimp only [t12871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30905_ok,t30906_ok,t30907_ok,t30908_ok,t30909_ok]
  decide +kernel
def t12870 : CertTree := (.conflictDup 5 7 8 10)
theorem t12870_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,6,0,5,3] [] [] t12870 = true := by
  decide +kernel
def t12869 : CertTree := (.conflictDup 4 6 8 10)
theorem t12869_ok : checkTreeNode 11 72 7 [0,1,0,4,6,2,0,0,5,3] [] [] t12869 = true := by
  decide +kernel
def t12868 : CertTree := (.dual 30 [(1,p 0x55528e622394818a30a510b),(2,p 0x2aa90730f18a40a5189),(2,p 0x153c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12868_ok : checkTreeNode 11 72 7 [0,1,6,4,0,2,0,0,5,3] [] [] t12868 = true := by
  decide +kernel
def t12867 : CertTree := (.advance 0 2 t30904)
theorem t12867_ok : checkTreeNode 11 72 7 [6,1,0,4,0,2,0,0,5,3] [] [] t12867 = true := by
  dsimp only [t12867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30904_ok]
  decide +kernel
def t12866 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12866_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,0,0,5,3] [6] [] t12866 = true := by
  decide +kernel
def t12865 : CertTree := (.branch false t30899 [(0,t30900),(2,t30901),(4,t30902),(6,t30903)])
theorem t12865_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,0,5,6,3] [] [] t12865 = true := by
  dsimp only [t12865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30899_ok,t30900_ok,t30901_ok,t30902_ok,t30903_ok]
  decide +kernel
def t12864 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t12864_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,6,5,0,3] [] [] t12864 = true := by
  decide +kernel
def t12863 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t12863_ok : checkTreeNode 11 72 7 [0,1,0,4,6,2,0,5,0,3] [] [] t12863 = true := by
  decide +kernel
def t12862 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12862_ok : checkTreeNode 11 72 7 [0,1,6,4,0,2,0,5,0,3] [] [] t12862 = true := by
  decide +kernel
def t12861 : CertTree := (.advance 0 2 t30898)
theorem t12861_ok : checkTreeNode 11 72 7 [6,1,0,4,0,2,0,5,0,3] [] [] t12861 = true := by
  dsimp only [t12861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30898_ok]
  decide +kernel
def t12860 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12860_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,0,5,0,3] [6] [] t12860 = true := by
  decide +kernel
def t12859 : CertTree := (.branch false t30892 [(2,t30893),(4,t30894),(6,t30895),(7,t30896),(8,t30897)])
theorem t12859_ok : checkTreeNode 11 72 7 [5,1,0,4,0,2,0,0,0,3] [] [] t12859 = true := by
  dsimp only [t12859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30892_ok,t30893_ok,t30894_ok,t30895_ok,t30896_ok,t30897_ok]
  decide +kernel
def t4099 : CertTree := (.dual 10000 [(1111,p 0xa94838a41879e4883109),(1667,p 0x6923863105),(555,p 0x84205),(1111,p 0x3)] [])
theorem t4099_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,4,0,5,3] [] [] t4099 = true := by
  decide +kernel
def t4098 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4098_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,4,5,0,3] [] [] t4098 = true := by
  decide +kernel
def t4097 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4097_ok : checkTreeNode 11 72 6 [0,1,0,0,5,2,4,0,0,3] [] [] t4097 = true := by
  decide +kernel
def t4096 : CertTree := (.dual 10001 [(769,p 0x1554a41c520c3c729068c3109),(385,p 0x1554a41c4a0c3c72904883109),(1154,p 0x129485),(1538,p 0x5)] [])
theorem t4096_ok : checkTreeNode 11 72 6 [0,1,0,5,0,2,4,0,0,3] [] [] t4096 = true := by
  decide +kernel
def t4095 : CertTree := (.conflictDup 1 3 5 7)
theorem t4095_ok : checkTreeNode 11 72 6 [0,1,5,0,0,2,4,0,0,3] [] [] t4095 = true := by
  decide +kernel
def t4094 : CertTree := (.conflictDup 0 2 5 7)
theorem t4094_ok : checkTreeNode 11 72 6 [5,1,0,0,0,2,4,0,0,3] [] [] t4094 = true := by
  decide +kernel
def t4093 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e68a310b),(2,p 0x2aa94838841879a5883109),(2,p 0x54a4206963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t4093_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,4,0,0,3] [5] [] t4093 = true := by
  decide +kernel
def t4092 : CertTree := (.advance 4 6 t12873)
theorem t4092_ok : checkTreeNode 11 72 6 [0,1,0,0,4,2,0,0,5,3] [] [] t4092 = true := by
  dsimp only [t4092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12873_ok]
  decide +kernel
def t4091 : CertTree := (.advance 4 6 t12872)
theorem t4091_ok : checkTreeNode 11 72 6 [0,1,0,0,4,2,0,5,0,3] [] [] t4091 = true := by
  dsimp only [t4091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12872_ok]
  decide +kernel
def t4090 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4090_ok : checkTreeNode 11 72 6 [0,1,0,0,4,2,5,0,0,3] [] [] t4090 = true := by
  decide +kernel
def t4089 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4089_ok : checkTreeNode 11 72 6 [0,1,0,5,4,2,0,0,0,3] [] [] t4089 = true := by
  decide +kernel
def t4088 : CertTree := (.conflictDup 1 3 4 6)
theorem t4088_ok : checkTreeNode 11 72 6 [0,1,5,0,4,2,0,0,0,3] [] [] t4088 = true := by
  decide +kernel
def t4087 : CertTree := (.conflictDup 0 2 4 6)
theorem t4087_ok : checkTreeNode 11 72 6 [5,1,0,0,4,2,0,0,0,3] [] [] t4087 = true := by
  decide +kernel
def t4086 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e68a310b),(2,p 0x2aaaa41cc1ce51a5883109),(2,p 0x1554f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t4086_ok : checkTreeNode 11 72 6 [0,1,0,0,4,2,0,0,0,3] [5] [] t4086 = true := by
  decide +kernel
def t4085 : CertTree := (.branch false t12866 [(0,t12867),(2,t12868),(4,t12869),(6,t12870),(7,t12871)])
theorem t4085_ok : checkTreeNode 11 72 6 [0,1,0,4,0,2,0,0,5,3] [] [] t4085 = true := by
  dsimp only [t4085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12866_ok,t12867_ok,t12868_ok,t12869_ok,t12870_ok,t12871_ok]
  decide +kernel
def t4084 : CertTree := (.branch false t12860 [(0,t12861),(2,t12862),(4,t12863),(6,t12864),(8,t12865)])
theorem t4084_ok : checkTreeNode 11 72 6 [0,1,0,4,0,2,0,5,0,3] [] [] t4084 = true := by
  dsimp only [t4084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12860_ok,t12861_ok,t12862_ok,t12863_ok,t12864_ok,t12865_ok]
  decide +kernel
def t4083 : CertTree := (.dual 10001 [(769,p 0x1554a41c520c3c729068c3109),(385,p 0x1554a41c4a0c3c72904883109),(1154,p 0x129485),(1538,p 0x5)] [])
theorem t4083_ok : checkTreeNode 11 72 6 [0,1,0,4,0,2,5,0,0,3] [] [] t4083 = true := by
  decide +kernel
def t4082 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4082_ok : checkTreeNode 11 72 6 [0,1,0,4,5,2,0,0,0,3] [] [] t4082 = true := by
  decide +kernel
def t4081 : CertTree := (.dual 9999 [(833,p 0x1555524e61e314818a30a5109),(417,p 0xaaa990730d18a40c5189),(208,p 0xaaa88e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t4081_ok : checkTreeNode 11 72 6 [0,1,5,4,0,2,0,0,0,3] [] [] t4081 = true := by
  decide +kernel
def t4080 : CertTree := (.advance 0 2 t12859)
theorem t4080_ok : checkTreeNode 11 72 6 [5,1,0,4,0,2,0,0,0,3] [] [] t4080 = true := by
  dsimp only [t4080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12859_ok]
  decide +kernel
def t4079 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t4079_ok : checkTreeNode 11 72 6 [0,1,0,4,0,2,0,0,0,3] [5] [] t4079 = true := by
  decide +kernel
def t968 : CertTree := (.branch false t4093 [(0,t4094),(2,t4095),(3,t4096),(4,t4097),(7,t4098),(8,t4099)])
theorem t968_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,4,0,0,3] [] [] t968 = true := by
  dsimp only [t968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4093_ok,t4094_ok,t4095_ok,t4096_ok,t4097_ok,t4098_ok,t4099_ok]
  decide +kernel
def t967 : CertTree := (.branch false t4086 [(0,t4087),(2,t4088),(3,t4089),(6,t4090),(7,t4091),(8,t4092)])
theorem t967_ok : checkTreeNode 11 72 5 [0,1,0,0,4,2,0,0,0,3] [] [] t967 = true := by
  dsimp only [t967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4086_ok,t4087_ok,t4088_ok,t4089_ok,t4090_ok,t4091_ok,t4092_ok]
  decide +kernel
def t966 : CertTree := (.branch false t4079 [(0,t4080),(2,t4081),(4,t4082),(6,t4083),(7,t4084),(8,t4085)])
theorem t966_ok : checkTreeNode 11 72 5 [0,1,0,4,0,2,0,0,0,3] [] [] t966 = true := by
  dsimp only [t966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4079_ok,t4080_ok,t4081_ok,t4082_ok,t4083_ok,t4084_ok,t4085_ok]
  decide +kernel
end Pure11L72
