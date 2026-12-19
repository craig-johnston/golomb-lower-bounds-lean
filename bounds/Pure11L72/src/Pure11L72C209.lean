import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227708 : CertTree := (.conflictDup 4 7 7 9)
theorem t227708_ok : checkTreeNode 11 72 16 [7,1,10,13,3,9,5,15,2,4] [] [] t227708 = true := by
  decide +kernel
def t227707 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227707_ok : checkTreeNode 11 72 16 [7,1,10,13,3,9,5,0,2,4] [15] [] t227707 = true := by
  decide +kernel
def t224341 : CertTree := (.branch false t227707 [(7,t227708)])
theorem t224341_ok : checkTreeNode 11 72 15 [7,1,10,13,3,9,5,0,2,4] [] [] t224341 = true := by
  dsimp only [t224341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227707_ok,t227708_ok]
  decide +kernel
def t216600 : CertTree := (.conflictDup 0 3 6 8)
theorem t216600_ok : checkTreeNode 11 72 14 [7,1,10,0,3,9,5,13,2,4] [] [] t216600 = true := by
  decide +kernel
def t216599 : CertTree := (.advance 5 7 t224341)
theorem t216599_ok : checkTreeNode 11 72 14 [7,1,10,13,3,9,5,0,2,4] [] [] t216599 = true := by
  dsimp only [t216599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224341_ok]
  decide +kernel
def t216598 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t216598_ok : checkTreeNode 11 72 14 [7,1,10,0,3,9,5,0,2,4] [13] [] t216598 = true := by
  decide +kernel
def t216597 : CertTree := (.conflictDup 4 7 7 10)
theorem t216597_ok : checkTreeNode 11 72 14 [7,1,9,12,3,11,5,13,2,4] [] [] t216597 = true := by
  decide +kernel
def t216596 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216596_ok : checkTreeNode 11 72 14 [7,1,9,12,3,11,5,0,2,4] [13] [] t216596 = true := by
  decide +kernel
def t200619 : CertTree := (.conflictDup 5 7 7 10)
theorem t200619_ok : checkTreeNode 11 72 13 [8,1,0,7,3,12,5,11,2,4] [] [] t200619 = true := by
  decide +kernel
def t200618 : CertTree := (.conflictDup 1 3 7 9)
theorem t200618_ok : checkTreeNode 11 72 13 [8,1,12,7,3,0,5,11,2,4] [] [] t200618 = true := by
  decide +kernel
def t200617 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200617_ok : checkTreeNode 11 72 13 [8,1,0,7,3,0,5,11,2,4] [12] [] t200617 = true := by
  decide +kernel
def t200616 : CertTree := (.conflictDup 4 6 7 9)
theorem t200616_ok : checkTreeNode 11 72 13 [8,1,0,7,3,11,5,12,2,4] [] [] t200616 = true := by
  decide +kernel
def t200615 : CertTree := (.conflictDup 2 4 4 7)
theorem t200615_ok : checkTreeNode 11 72 13 [8,1,12,7,3,11,5,0,2,4] [] [] t200615 = true := by
  decide +kernel
def t200614 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200614_ok : checkTreeNode 11 72 13 [8,1,0,7,3,11,5,0,2,4] [12] [] t200614 = true := by
  decide +kernel
def t200613 : CertTree := (.branch false t216598 [(3,t216599),(7,t216600)])
theorem t200613_ok : checkTreeNode 11 72 13 [7,1,10,0,3,9,5,0,2,4] [] [] t200613 = true := by
  dsimp only [t200613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216598_ok,t216599_ok,t216600_ok]
  decide +kernel
def t200612 : CertTree := (.conflictDup 4 6 7 9)
theorem t200612_ok : checkTreeNode 11 72 13 [7,1,9,0,3,11,5,12,2,4] [] [] t200612 = true := by
  decide +kernel
def t200611 : CertTree := (.branch false t216596 [(7,t216597)])
theorem t200611_ok : checkTreeNode 11 72 13 [7,1,9,12,3,11,5,0,2,4] [] [] t200611 = true := by
  dsimp only [t200611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216596_ok,t216597_ok]
  decide +kernel
def t200610 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200610_ok : checkTreeNode 11 72 13 [7,1,9,0,3,11,5,0,2,4] [12] [] t200610 = true := by
  decide +kernel
def t200609 : CertTree := (.conflictDup 3 5 7 9)
theorem t200609_ok : checkTreeNode 11 72 13 [7,1,9,11,3,0,5,12,2,4] [] [] t200609 = true := by
  decide +kernel
def t200608 : CertTree := (.conflictDup 0 3 5 7)
theorem t200608_ok : checkTreeNode 11 72 13 [7,1,9,11,3,12,5,0,2,4] [] [] t200608 = true := by
  decide +kernel
def t200607 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200607_ok : checkTreeNode 11 72 13 [7,1,9,11,3,0,5,0,2,4] [12] [] t200607 = true := by
  decide +kernel
def t173826 : CertTree := (.branch false t200617 [(2,t200618),(5,t200619)])
theorem t173826_ok : checkTreeNode 11 72 12 [8,1,0,7,3,0,5,11,2,4] [] [] t173826 = true := by
  dsimp only [t173826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200617_ok,t200618_ok,t200619_ok]
  decide +kernel
def t173825 : CertTree := (.branch false t200614 [(2,t200615),(7,t200616)])
theorem t173825_ok : checkTreeNode 11 72 12 [8,1,0,7,3,11,5,0,2,4] [] [] t173825 = true := by
  dsimp only [t173825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200614_ok,t200615_ok,t200616_ok]
  decide +kernel
def t173824 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t173824_ok : checkTreeNode 11 72 12 [8,1,11,7,3,0,5,0,2,4] [] [] t173824 = true := by
  decide +kernel
def t173823 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t173823_ok : checkTreeNode 11 72 12 [8,1,0,7,3,0,5,0,2,4] [11] [] t173823 = true := by
  decide +kernel
def t173822 : CertTree := (.conflictDup 4 7 7 10)
theorem t173822_ok : checkTreeNode 11 72 12 [7,1,0,10,3,9,5,11,2,4] [] [] t173822 = true := by
  decide +kernel
def t173821 : CertTree := (.conflictDup 1 3 4 6)
theorem t173821_ok : checkTreeNode 11 72 12 [7,1,11,10,3,9,5,0,2,4] [] [] t173821 = true := by
  decide +kernel
def t173820 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173820_ok : checkTreeNode 11 72 12 [7,1,0,10,3,9,5,0,2,4] [11] [] t173820 = true := by
  decide +kernel
def t173819 : CertTree := (.advance 4 6 t200613)
theorem t173819_ok : checkTreeNode 11 72 12 [7,1,10,0,3,9,5,0,2,4] [] [] t173819 = true := by
  dsimp only [t173819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200613_ok]
  decide +kernel
def t173818 : CertTree := (.conflictDup 4 6 7 9)
theorem t173818_ok : checkTreeNode 11 72 12 [7,1,0,9,3,10,5,11,2,4] [] [] t173818 = true := by
  decide +kernel
def t173817 : CertTree := (.conflictDup 1 3 3 5)
theorem t173817_ok : checkTreeNode 11 72 12 [7,1,11,9,3,10,5,0,2,4] [] [] t173817 = true := by
  decide +kernel
def t173816 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173816_ok : checkTreeNode 11 72 12 [7,1,0,9,3,10,5,0,2,4] [11] [] t173816 = true := by
  decide +kernel
def t173815 : CertTree := (.conflictDup 0 3 7 10)
theorem t173815_ok : checkTreeNode 11 72 12 [7,1,9,0,3,0,5,11,2,4] [] [] t173815 = true := by
  decide +kernel
def t173814 : CertTree := (.branch false t200610 [(3,t200611),(7,t200612)])
theorem t173814_ok : checkTreeNode 11 72 12 [7,1,9,0,3,11,5,0,2,4] [] [] t173814 = true := by
  dsimp only [t173814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200610_ok,t200611_ok,t200612_ok]
  decide +kernel
def t173813 : CertTree := (.branch false t200607 [(5,t200608),(7,t200609)])
theorem t173813_ok : checkTreeNode 11 72 12 [7,1,9,11,3,0,5,0,2,4] [] [] t173813 = true := by
  dsimp only [t173813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200607_ok,t200608_ok,t200609_ok]
  decide +kernel
def t173812 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t173812_ok : checkTreeNode 11 72 12 [7,1,9,0,3,0,5,0,2,4] [11] [] t173812 = true := by
  decide +kernel
def t139129 : CertTree := (.branch false t173823 [(2,t173824),(5,t173825),(7,t173826)])
theorem t139129_ok : checkTreeNode 11 72 11 [8,1,0,7,3,0,5,0,2,4] [] [] t139129 = true := by
  dsimp only [t139129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173823_ok,t173824_ok,t173825_ok,t173826_ok]
  decide +kernel
def t139128 : CertTree := (.conflictDup 4 6 7 9)
theorem t139128_ok : checkTreeNode 11 72 11 [7,1,0,0,3,9,5,10,2,4] [] [] t139128 = true := by
  decide +kernel
def t139127 : CertTree := (.branch false t173820 [(2,t173821),(7,t173822)])
theorem t139127_ok : checkTreeNode 11 72 11 [7,1,0,10,3,9,5,0,2,4] [] [] t139127 = true := by
  dsimp only [t139127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173820_ok,t173821_ok,t173822_ok]
  decide +kernel
def t139126 : CertTree := (.advance 1 3 t173819)
theorem t139126_ok : checkTreeNode 11 72 11 [7,1,10,0,3,9,5,0,2,4] [] [] t139126 = true := by
  dsimp only [t139126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173819_ok]
  decide +kernel
def t139125 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139125_ok : checkTreeNode 11 72 11 [7,1,0,0,3,9,5,0,2,4] [10] [] t139125 = true := by
  decide +kernel
def t139124 : CertTree := (.conflictDup 3 5 7 9)
theorem t139124_ok : checkTreeNode 11 72 11 [7,1,0,9,3,0,5,10,2,4] [] [] t139124 = true := by
  decide +kernel
def t139123 : CertTree := (.branch false t173816 [(2,t173817),(7,t173818)])
theorem t139123_ok : checkTreeNode 11 72 11 [7,1,0,9,3,10,5,0,2,4] [] [] t139123 = true := by
  dsimp only [t139123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173816_ok,t173817_ok,t173818_ok]
  decide +kernel
def t139122 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t139122_ok : checkTreeNode 11 72 11 [7,1,10,9,3,0,5,0,2,4] [] [] t139122 = true := by
  decide +kernel
def t139121 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139121_ok : checkTreeNode 11 72 11 [7,1,0,9,3,0,5,0,2,4] [10] [] t139121 = true := by
  decide +kernel
def t139120 : CertTree := (.branch false t173812 [(3,t173813),(5,t173814),(7,t173815)])
theorem t139120_ok : checkTreeNode 11 72 11 [7,1,9,0,3,0,5,0,2,4] [] [] t139120 = true := by
  dsimp only [t139120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173812_ok,t173813_ok,t173814_ok,t173815_ok]
  decide +kernel
def t100170 : CertTree := (.advance 3 5 t139129)
theorem t100170_ok : checkTreeNode 11 72 10 [8,1,0,7,3,0,5,0,2,4] [] [] t100170 = true := by
  dsimp only [t100170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139129_ok]
  decide +kernel
def t100169 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t100169_ok : checkTreeNode 11 72 10 [7,1,0,0,3,0,5,9,2,4] [] [] t100169 = true := by
  decide +kernel
def t100168 : CertTree := (.branch false t139125 [(2,t139126),(3,t139127),(7,t139128)])
theorem t100168_ok : checkTreeNode 11 72 10 [7,1,0,0,3,9,5,0,2,4] [] [] t100168 = true := by
  dsimp only [t100168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139125_ok,t139126_ok,t139127_ok,t139128_ok]
  decide +kernel
def t100167 : CertTree := (.branch false t139121 [(2,t139122),(5,t139123),(7,t139124)])
theorem t100167_ok : checkTreeNode 11 72 10 [7,1,0,9,3,0,5,0,2,4] [] [] t100167 = true := by
  dsimp only [t100167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139121_ok,t139122_ok,t139123_ok,t139124_ok]
  decide +kernel
def t100166 : CertTree := (.advance 1 3 t139120)
theorem t100166_ok : checkTreeNode 11 72 10 [7,1,9,0,3,0,5,0,2,4] [] [] t100166 = true := by
  dsimp only [t100166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139120_ok]
  decide +kernel
def t100165 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100165_ok : checkTreeNode 11 72 10 [7,1,0,0,3,0,5,0,2,4] [9] [] t100165 = true := by
  decide +kernel
def t61796 : CertTree := (.conflictDup 3 5 7 9)
theorem t61796_ok : checkTreeNode 11 72 9 [0,1,0,7,3,0,5,8,2,4] [] [] t61796 = true := by
  decide +kernel
def t61795 : CertTree := (.dual 9999 [(667,p 0xa94838941858a3109),(666,p 0xa9483884185883109),(4667,p 0x3)] [])
theorem t61795_ok : checkTreeNode 11 72 9 [0,1,0,7,3,8,5,0,2,4] [] [] t61795 = true := by
  decide +kernel
def t61794 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61794_ok : checkTreeNode 11 72 9 [0,1,8,7,3,0,5,0,2,4] [] [] t61794 = true := by
  decide +kernel
def t61793 : CertTree := (.advance 0 2 t100170)
theorem t61793_ok : checkTreeNode 11 72 9 [8,1,0,7,3,0,5,0,2,4] [] [] t61793 = true := by
  dsimp only [t61793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100170_ok]
  decide +kernel
def t61792 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61792_ok : checkTreeNode 11 72 9 [0,1,0,7,3,0,5,0,2,4] [8] [] t61792 = true := by
  decide +kernel
def t61791 : CertTree := (.branch false t100165 [(2,t100166),(3,t100167),(5,t100168),(7,t100169)])
theorem t61791_ok : checkTreeNode 11 72 9 [7,1,0,0,3,0,5,0,2,4] [] [] t61791 = true := by
  dsimp only [t61791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100165_ok,t100166_ok,t100167_ok,t100168_ok,t100169_ok]
  decide +kernel
def t31572 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t31572_ok : checkTreeNode 11 72 8 [0,1,0,0,3,0,5,7,2,4] [] [] t31572 = true := by
  decide +kernel
def t31571 : CertTree := (.dual 2 [(1,p 0x2508163863105)] [])
theorem t31571_ok : checkTreeNode 11 72 8 [0,1,0,0,3,7,5,0,2,4] [] [] t31571 = true := by
  decide +kernel
def t31570 : CertTree := (.branch false t61792 [(0,t61793),(2,t61794),(5,t61795),(7,t61796)])
theorem t31570_ok : checkTreeNode 11 72 8 [0,1,0,7,3,0,5,0,2,4] [] [] t31570 = true := by
  dsimp only [t31570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61792_ok,t61793_ok,t61794_ok,t61795_ok,t61796_ok]
  decide +kernel
def t31569 : CertTree := (.dual 10000 [(128,p 0x54a41ca94628f18830c410b),(1410,p 0x54a41c78e628b14830a4107),(2565,p 0xc6305)] [])
theorem t31569_ok : checkTreeNode 11 72 8 [0,1,7,0,3,0,5,0,2,4] [] [] t31569 = true := by
  decide +kernel
def t31568 : CertTree := (.advance 0 2 t61791)
theorem t31568_ok : checkTreeNode 11 72 8 [7,1,0,0,3,0,5,0,2,4] [] [] t31568 = true := by
  dsimp only [t31568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61791_ok]
  decide +kernel
def t31567 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t31567_ok : checkTreeNode 11 72 8 [0,1,0,0,3,0,5,0,2,4] [7] [] t31567 = true := by
  decide +kernel
def t31566 : CertTree := (.dual 10004 [(667,p 0x2a51cc28e51e68c3109),(1333,p 0x1ce7163863105),(333,p 0x3863105)] [])
theorem t31566_ok : checkTreeNode 11 72 8 [0,1,0,0,3,5,0,7,2,4] [] [] t31566 = true := by
  decide +kernel
def t31565 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t31565_ok : checkTreeNode 11 72 8 [0,1,0,0,3,5,7,0,2,4] [] [] t31565 = true := by
  decide +kernel
def t31564 : CertTree := (.dual 10000 [(227,p 0x55528e614728939068c310b),(682,p 0x55524e60e728739068c310b),(455,p 0xa8e7385),(4545,p 0x3)] [])
theorem t31564_ok : checkTreeNode 11 72 8 [0,1,0,7,3,5,0,0,2,4] [] [] t31564 = true := by
  decide +kernel
def t31563 : CertTree := (.conflictDup 1 3 4 6)
theorem t31563_ok : checkTreeNode 11 72 8 [0,1,7,0,3,5,0,0,2,4] [] [] t31563 = true := by
  decide +kernel
def t31562 : CertTree := (.conflictDup 0 2 4 6)
theorem t31562_ok : checkTreeNode 11 72 8 [7,1,0,0,3,5,0,0,2,4] [] [] t31562 = true := by
  decide +kernel
def t31561 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t31561_ok : checkTreeNode 11 72 8 [0,1,0,0,3,5,0,0,2,4] [7] [] t31561 = true := by
  decide +kernel
def t31560 : CertTree := (.dual 50 [(2,p 0x2aa92628931068c310b),(1,p 0x2a88e628731068a310b),(2,p 0x2a78e628731058a310b),(25,p 0x3)] [])
theorem t31560_ok : checkTreeNode 11 72 8 [0,1,0,5,3,0,0,7,2,4] [] [] t31560 = true := by
  decide +kernel
def t31559 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t31559_ok : checkTreeNode 11 72 8 [0,1,0,5,3,0,7,0,2,4] [] [] t31559 = true := by
  decide +kernel
def t31558 : CertTree := (.dual 10000 [(227,p 0x55528e614728939068c310b),(682,p 0x55524e60e728739068c310b),(455,p 0xa8e7385),(4545,p 0x3)] [])
theorem t31558_ok : checkTreeNode 11 72 8 [0,1,0,5,3,7,0,0,2,4] [] [] t31558 = true := by
  decide +kernel
def t31557 : CertTree := (.conflictDup 1 3 3 5)
theorem t31557_ok : checkTreeNode 11 72 8 [0,1,7,5,3,0,0,0,2,4] [] [] t31557 = true := by
  decide +kernel
def t31556 : CertTree := (.conflictDup 0 2 3 5)
theorem t31556_ok : checkTreeNode 11 72 8 [7,1,0,5,3,0,0,0,2,4] [] [] t31556 = true := by
  decide +kernel
def t31555 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t31555_ok : checkTreeNode 11 72 8 [0,1,0,5,3,0,0,0,2,4] [7] [] t31555 = true := by
  decide +kernel
def t13254 : CertTree := (.branch false t31567 [(0,t31568),(2,t31569),(3,t31570),(5,t31571),(7,t31572)])
theorem t13254_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,5,0,2,4] [] [] t13254 = true := by
  dsimp only [t13254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31567_ok,t31568_ok,t31569_ok,t31570_ok,t31571_ok,t31572_ok]
  decide +kernel
def t13253 : CertTree := (.branch false t31561 [(0,t31562),(2,t31563),(3,t31564),(6,t31565),(7,t31566)])
theorem t13253_ok : checkTreeNode 11 72 7 [0,1,0,0,3,5,0,0,2,4] [] [] t13253 = true := by
  dsimp only [t13253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31561_ok,t31562_ok,t31563_ok,t31564_ok,t31565_ok,t31566_ok]
  decide +kernel
def t13252 : CertTree := (.branch false t31555 [(0,t31556),(2,t31557),(5,t31558),(6,t31559),(7,t31560)])
theorem t13252_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,0,0,2,4] [] [] t13252 = true := by
  dsimp only [t13252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31555_ok,t31556_ok,t31557_ok,t31558_ok,t31559_ok,t31560_ok]
  decide +kernel
def t4281 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t4281_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,0,5,2,4] [] [] t4281 = true := by
  decide +kernel
def t4280 : CertTree := (.advance 8 10 t13254)
theorem t4280_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,5,0,2,4] [] [] t4280 = true := by
  dsimp only [t4280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13254_ok]
  decide +kernel
def t4279 : CertTree := (.advance 8 10 t13253)
theorem t4279_ok : checkTreeNode 11 72 6 [0,1,0,0,3,5,0,0,2,4] [] [] t4279 = true := by
  dsimp only [t4279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13253_ok]
  decide +kernel
def t4278 : CertTree := (.advance 8 10 t13252)
theorem t4278_ok : checkTreeNode 11 72 6 [0,1,0,5,3,0,0,0,2,4] [] [] t4278 = true := by
  dsimp only [t4278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13252_ok]
  decide +kernel
def t4277 : CertTree := (.conflictDup 1 3 8 10)
theorem t4277_ok : checkTreeNode 11 72 6 [0,1,5,0,3,0,0,0,2,4] [] [] t4277 = true := by
  decide +kernel
def t4276 : CertTree := (.conflictDup 0 2 8 10)
theorem t4276_ok : checkTreeNode 11 72 6 [5,1,0,0,3,0,0,0,2,4] [] [] t4276 = true := by
  decide +kernel
def t4275 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t4275_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,0,0,2,4] [5] [] t4275 = true := by
  decide +kernel
def t1062 : CertTree := (.dual 30 [(1,p 0xa94a49554a39889e68a310b),(2,p 0xa94a49554839879a5883109),(2,p 0xa94a4953c73986963863107),(1,p 0xa94a48739c5884205),(9,p 0x14a503)] [])
theorem t1062_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,0,2,0] [4] [] t1062 = true := by
  decide +kernel
def t1061 : CertTree := (.branch false t4275 [(0,t4276),(2,t4277),(3,t4278),(5,t4279),(6,t4280),(7,t4281)])
theorem t1061_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,0,2,4] [] [] t1061 = true := by
  dsimp only [t1061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4275_ok,t4276_ok,t4277_ok,t4278_ok,t4279_ok,t4280_ok,t4281_ok]
  decide +kernel
end Pure11L72
