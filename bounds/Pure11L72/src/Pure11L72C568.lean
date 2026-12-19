import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224326 : CertTree := (.conflictDup 2 4 6 9)
theorem t224326_ok : checkTreeNode 11 72 15 [3,1,12,9,11,6,14,5,2,8] [] [] t224326 = true := by
  decide +kernel
def t224325 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t224325_ok : checkTreeNode 11 72 15 [3,1,12,9,11,6,0,5,2,8] [14] [] t224325 = true := by
  decide +kernel
def t216541 : CertTree := (.branch false t224325 [(6,t224326)])
theorem t216541_ok : checkTreeNode 11 72 14 [3,1,12,9,11,6,0,5,2,8] [] [] t216541 = true := by
  dsimp only [t216541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224325_ok,t224326_ok]
  decide +kernel
def t216540 : CertTree := (.conflictDup 0 3 7 10)
theorem t216540_ok : checkTreeNode 11 72 14 [3,1,13,8,6,9,11,5,2,10] [] [] t216540 = true := by
  decide +kernel
def t216539 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216539_ok : checkTreeNode 11 72 14 [3,1,0,8,6,9,11,5,2,10] [13] [] t216539 = true := by
  decide +kernel
def t216538 : CertTree := (.conflictDup 1 5 6 10)
theorem t216538_ok : checkTreeNode 11 72 14 [3,1,13,6,8,10,12,5,2,9] [] [] t216538 = true := by
  decide +kernel
def t216537 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216537_ok : checkTreeNode 11 72 14 [3,1,0,6,8,10,12,5,2,9] [13] [] t216537 = true := by
  decide +kernel
def t201863 : CertTree := (.conflictDup 4 6 8 10)
theorem t201863_ok : checkTreeNode 11 72 13 [7,1,3,0,5,9,10,6,12,2] [] [] t201863 = true := by
  decide +kernel
def t201862 : CertTree := (.conflictDup 1 4 6 8)
theorem t201862_ok : checkTreeNode 11 72 13 [7,1,3,12,5,9,10,6,0,2] [] [] t201862 = true := by
  decide +kernel
def t201861 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201861_ok : checkTreeNode 11 72 13 [7,1,3,0,5,9,10,6,0,2] [12] [] t201861 = true := by
  decide +kernel
def t201860 : CertTree := (.conflictDup 4 6 8 10)
theorem t201860_ok : checkTreeNode 11 72 13 [7,1,3,0,5,9,6,10,12,2] [] [] t201860 = true := by
  decide +kernel
def t201859 : CertTree := (.conflictDup 1 4 6 8)
theorem t201859_ok : checkTreeNode 11 72 13 [7,1,3,12,5,9,6,10,0,2] [] [] t201859 = true := by
  decide +kernel
def t201858 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201858_ok : checkTreeNode 11 72 13 [7,1,3,0,5,9,6,10,0,2] [12] [] t201858 = true := by
  decide +kernel
def t200436 : CertTree := (.conflictDup 4 6 6 8)
theorem t200436_ok : checkTreeNode 11 72 13 [3,1,0,9,11,6,12,5,2,8] [] [] t200436 = true := by
  decide +kernel
def t200435 : CertTree := (.advance 1 3 t216541)
theorem t200435_ok : checkTreeNode 11 72 13 [3,1,12,9,11,6,0,5,2,8] [] [] t200435 = true := by
  dsimp only [t200435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216541_ok]
  decide +kernel
def t200434 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200434_ok : checkTreeNode 11 72 13 [3,1,0,9,11,6,0,5,2,8] [12] [] t200434 = true := by
  decide +kernel
def t200433 : CertTree := (.conflictDup 3 5 5 7)
theorem t200433_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,12,5,2,9] [] [] t200433 = true := by
  decide +kernel
def t200432 : CertTree := (.conflictDup 0 3 7 10)
theorem t200432_ok : checkTreeNode 11 72 13 [3,1,12,10,8,6,0,5,2,9] [] [] t200432 = true := by
  decide +kernel
def t200431 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200431_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,0,5,2,9] [12] [] t200431 = true := by
  decide +kernel
def t200430 : CertTree := (.branch false t216539 [(2,t216540)])
theorem t200430_ok : checkTreeNode 11 72 13 [3,1,0,8,6,9,11,5,2,10] [] [] t200430 = true := by
  dsimp only [t200430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216539_ok,t216540_ok]
  decide +kernel
def t200429 : CertTree := (.branch false t216537 [(2,t216538)])
theorem t200429_ok : checkTreeNode 11 72 13 [3,1,0,6,8,10,12,5,2,9] [] [] t200429 = true := by
  dsimp only [t200429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216537_ok,t216538_ok]
  decide +kernel
def t200428 : CertTree := (.conflictDup 0 3 7 10)
theorem t200428_ok : checkTreeNode 11 72 13 [3,1,12,6,8,10,0,5,2,9] [] [] t200428 = true := by
  decide +kernel
def t200427 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200427_ok : checkTreeNode 11 72 13 [3,1,0,6,8,10,0,5,2,9] [12] [] t200427 = true := by
  decide +kernel
def t175319 : CertTree := (.branch false t201861 [(3,t201862),(8,t201863)])
theorem t175319_ok : checkTreeNode 11 72 12 [7,1,3,0,5,9,10,6,0,2] [] [] t175319 = true := by
  dsimp only [t175319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201861_ok,t201862_ok,t201863_ok]
  decide +kernel
def t175318 : CertTree := (.branch false t201858 [(3,t201859),(8,t201860)])
theorem t175318_ok : checkTreeNode 11 72 12 [7,1,3,0,5,9,6,10,0,2] [] [] t175318 = true := by
  dsimp only [t175318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201858_ok,t201859_ok,t201860_ok]
  decide +kernel
def t173532 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t173532_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,11,5,2,8] [] [] t173532 = true := by
  decide +kernel
def t173531 : CertTree := (.branch false t200434 [(2,t200435),(6,t200436)])
theorem t173531_ok : checkTreeNode 11 72 12 [3,1,0,9,11,6,0,5,2,8] [] [] t173531 = true := by
  dsimp only [t173531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200434_ok,t200435_ok,t200436_ok]
  decide +kernel
def t173530 : CertTree := (.conflictDup 0 3 7 10)
theorem t173530_ok : checkTreeNode 11 72 12 [3,1,11,9,0,6,0,5,2,8] [] [] t173530 = true := by
  decide +kernel
def t173529 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173529_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,0,5,2,8] [11] [] t173529 = true := by
  decide +kernel
def t173528 : CertTree := (.branch false t200431 [(2,t200432),(6,t200433)])
theorem t173528_ok : checkTreeNode 11 72 12 [3,1,0,10,8,6,0,5,2,9] [] [] t173528 = true := by
  dsimp only [t173528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200431_ok,t200432_ok,t200433_ok]
  decide +kernel
def t173527 : CertTree := (.dual 9999 [(3333,p 0x1c318818c2)] [])
theorem t173527_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,11,5,2,10] [] [] t173527 = true := by
  decide +kernel
def t173526 : CertTree := (.conflictDup 1 3 8 10)
theorem t173526_ok : checkTreeNode 11 72 12 [3,1,11,9,6,8,0,5,2,10] [] [] t173526 = true := by
  decide +kernel
def t173525 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173525_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,0,5,2,10] [11] [] t173525 = true := by
  decide +kernel
def t173524 : CertTree := (.advance 8 10 t200430)
theorem t173524_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,11,5,2,10] [] [] t173524 = true := by
  dsimp only [t173524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200430_ok]
  decide +kernel
def t173523 : CertTree := (.conflictDup 1 3 8 10)
theorem t173523_ok : checkTreeNode 11 72 12 [3,1,11,8,6,9,0,5,2,10] [] [] t173523 = true := by
  decide +kernel
def t173522 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173522_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,0,5,2,10] [11] [] t173522 = true := by
  decide +kernel
def t173521 : CertTree := (.branch false t200427 [(2,t200428),(6,t200429)])
theorem t173521_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,0,5,2,9] [] [] t173521 = true := by
  dsimp only [t173521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200427_ok,t200428_ok,t200429_ok]
  decide +kernel
def t140728 : CertTree := (.dual 10003 [(1429,p 0x44731458a41852082102),(2857,p 0x318c)] [])
theorem t140728_ok : checkTreeNode 11 72 11 [7,1,3,0,5,0,9,6,10,2] [] [] t140728 = true := by
  decide +kernel
def t140727 : CertTree := (.conflictDup 4 6 6 8)
theorem t140727_ok : checkTreeNode 11 72 11 [7,1,3,0,5,10,9,6,0,2] [] [] t140727 = true := by
  decide +kernel
def t140726 : CertTree := (.conflictDup 3 5 6 8)
theorem t140726_ok : checkTreeNode 11 72 11 [7,1,3,10,5,0,9,6,0,2] [] [] t140726 = true := by
  decide +kernel
def t140725 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t140725_ok : checkTreeNode 11 72 11 [7,1,3,0,5,0,9,6,0,2] [10] [] t140725 = true := by
  decide +kernel
def t140724 : CertTree := (.dual 4 [(1,p 0x41ce2c420c2104),(2,p 0x39ce)] [])
theorem t140724_ok : checkTreeNode 11 72 11 [7,1,3,0,5,9,0,6,10,2] [] [] t140724 = true := by
  decide +kernel
def t140723 : CertTree := (.advance 0 3 t175319)
theorem t140723_ok : checkTreeNode 11 72 11 [7,1,3,0,5,9,10,6,0,2] [] [] t140723 = true := by
  dsimp only [t140723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175319_ok]
  decide +kernel
def t140722 : CertTree := (.conflictDup 1 4 4 6)
theorem t140722_ok : checkTreeNode 11 72 11 [7,1,3,10,5,9,0,6,0,2] [] [] t140722 = true := by
  decide +kernel
def t140721 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t140721_ok : checkTreeNode 11 72 11 [7,1,3,0,5,9,0,6,0,2] [10] [] t140721 = true := by
  decide +kernel
def t140720 : CertTree := (.dual 10003 [(1429,p 0x44731458a41852082102),(2857,p 0x318c)] [])
theorem t140720_ok : checkTreeNode 11 72 11 [7,1,3,0,5,0,6,9,10,2] [] [] t140720 = true := by
  decide +kernel
def t140719 : CertTree := (.conflictDup 4 6 6 8)
theorem t140719_ok : checkTreeNode 11 72 11 [7,1,3,0,5,10,6,9,0,2] [] [] t140719 = true := by
  decide +kernel
def t140718 : CertTree := (.conflictDup 3 5 6 8)
theorem t140718_ok : checkTreeNode 11 72 11 [7,1,3,10,5,0,6,9,0,2] [] [] t140718 = true := by
  decide +kernel
def t140717 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t140717_ok : checkTreeNode 11 72 11 [7,1,3,0,5,0,6,9,0,2] [10] [] t140717 = true := by
  decide +kernel
def t140716 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t140716_ok : checkTreeNode 11 72 11 [7,1,3,0,5,9,6,0,10,2] [] [] t140716 = true := by
  decide +kernel
def t140715 : CertTree := (.advance 0 3 t175318)
theorem t140715_ok : checkTreeNode 11 72 11 [7,1,3,0,5,9,6,10,0,2] [] [] t140715 = true := by
  dsimp only [t140715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175318_ok]
  decide +kernel
def t140714 : CertTree := (.conflictDup 3 5 5 7)
theorem t140714_ok : checkTreeNode 11 72 11 [7,1,3,10,5,9,6,0,0,2] [] [] t140714 = true := by
  decide +kernel
def t140713 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t140713_ok : checkTreeNode 11 72 11 [7,1,3,0,5,9,6,0,0,2] [10] [] t140713 = true := by
  decide +kernel
def t138852 : CertTree := (.branch false t173529 [(2,t173530),(4,t173531),(6,t173532)])
theorem t138852_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,0,5,2,8] [] [] t138852 = true := by
  dsimp only [t138852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173529_ok,t173530_ok,t173531_ok,t173532_ok]
  decide +kernel
def t138851 : CertTree := (.conflictDup 5 7 7 10)
theorem t138851_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,10,5,2,9] [] [] t138851 = true := by
  decide +kernel
def t138850 : CertTree := (.advance 8 10 t173528)
theorem t138850_ok : checkTreeNode 11 72 11 [3,1,0,10,8,6,0,5,2,9] [] [] t138850 = true := by
  dsimp only [t138850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173528_ok]
  decide +kernel
def t138849 : CertTree := (.conflictDup 1 3 8 10)
theorem t138849_ok : checkTreeNode 11 72 11 [3,1,10,0,8,6,0,5,2,9] [] [] t138849 = true := by
  decide +kernel
def t138848 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138848_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,0,5,2,9] [10] [] t138848 = true := by
  decide +kernel
def t138847 : CertTree := (.conflictDup 3 5 7 10)
theorem t138847_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,0,5,2,10] [] [] t138847 = true := by
  decide +kernel
def t138846 : CertTree := (.conflictDup 3 5 6 9)
theorem t138846_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,10,5,2,0] [] [] t138846 = true := by
  decide +kernel
def t138845 : CertTree := (.conflictDup 0 3 4 6)
theorem t138845_ok : checkTreeNode 11 72 11 [3,1,10,9,8,6,0,5,2,0] [] [] t138845 = true := by
  decide +kernel
def t138844 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138844_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,0,5,2,0] [10] [] t138844 = true := by
  decide +kernel
def t138843 : CertTree := (.conflictDup 5 7 7 10)
theorem t138843_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,10,5,2,9] [] [] t138843 = true := by
  decide +kernel
def t138842 : CertTree := (.conflictDup 4 6 7 10)
theorem t138842_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,0,5,2,9] [] [] t138842 = true := by
  decide +kernel
def t138841 : CertTree := (.conflictDup 1 3 8 10)
theorem t138841_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,0,5,2,9] [] [] t138841 = true := by
  decide +kernel
def t138840 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138840_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,0,5,2,9] [10] [] t138840 = true := by
  decide +kernel
def t138839 : CertTree := (.dual 9 [(1,p 0xb24418820c2),(1,p 0xb1c318818c2),(2,p 0x2108)] [])
theorem t138839_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,10,5,2,9] [] [] t138839 = true := by
  decide +kernel
def t138838 : CertTree := (.conflictDup 3 5 7 10)
theorem t138838_ok : checkTreeNode 11 72 11 [3,1,0,10,6,8,0,5,2,9] [] [] t138838 = true := by
  decide +kernel
def t138837 : CertTree := (.conflictDup 1 3 8 10)
theorem t138837_ok : checkTreeNode 11 72 11 [3,1,10,0,6,8,0,5,2,9] [] [] t138837 = true := by
  decide +kernel
def t138836 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138836_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,0,5,2,9] [10] [] t138836 = true := by
  decide +kernel
def t138835 : CertTree := (.branch false t173525 [(2,t173526),(6,t173527)])
theorem t138835_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,0,5,2,10] [] [] t138835 = true := by
  dsimp only [t138835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173525_ok,t173526_ok,t173527_ok]
  decide +kernel
def t138834 : CertTree := (.conflictDup 3 5 6 8)
theorem t138834_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,10,5,2,0] [] [] t138834 = true := by
  decide +kernel
def t138833 : CertTree := (.conflictDup 0 3 4 6)
theorem t138833_ok : checkTreeNode 11 72 11 [3,1,10,9,6,8,0,5,2,0] [] [] t138833 = true := by
  decide +kernel
def t138832 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138832_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,0,5,2,0] [10] [] t138832 = true := by
  decide +kernel
def t138831 : CertTree := (.dual 2 [(1,p 0xd18c50e18c4)] [])
theorem t138831_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,10,5,2,9] [] [] t138831 = true := by
  decide +kernel
def t138830 : CertTree := (.conflictDup 4 6 7 10)
theorem t138830_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,0,5,2,9] [] [] t138830 = true := by
  decide +kernel
def t138829 : CertTree := (.conflictDup 1 3 8 10)
theorem t138829_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,0,5,2,9] [] [] t138829 = true := by
  decide +kernel
def t138828 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138828_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,0,5,2,9] [10] [] t138828 = true := by
  decide +kernel
def t138827 : CertTree := (.branch false t173522 [(2,t173523),(6,t173524)])
theorem t138827_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,0,5,2,10] [] [] t138827 = true := by
  dsimp only [t138827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173522_ok,t173523_ok,t173524_ok]
  decide +kernel
def t138826 : CertTree := (.conflictDup 4 6 6 8)
theorem t138826_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,10,5,2,0] [] [] t138826 = true := by
  decide +kernel
def t138825 : CertTree := (.conflictDup 0 3 3 5)
theorem t138825_ok : checkTreeNode 11 72 11 [3,1,10,8,6,9,0,5,2,0] [] [] t138825 = true := by
  decide +kernel
def t138824 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138824_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,0,5,2,0] [10] [] t138824 = true := by
  decide +kernel
def t138823 : CertTree := (.dual 9 [(1,p 0x1e294824418820c2),(1,p 0x1a29481c318818c2),(2,p 0x294a)] [])
theorem t138823_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,10,5,2,9] [] [] t138823 = true := by
  decide +kernel
def t138822 : CertTree := (.conflictDup 3 5 7 10)
theorem t138822_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,0,5,2,9] [] [] t138822 = true := by
  decide +kernel
def t138821 : CertTree := (.conflictDup 1 3 8 10)
theorem t138821_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,0,5,2,9] [] [] t138821 = true := by
  decide +kernel
def t138820 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138820_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,0,5,2,9] [10] [] t138820 = true := by
  decide +kernel
def t138819 : CertTree := (.dual 5 [(1,p 0x1e318a24418818c2),(2,p 0x318c)] [])
theorem t138819_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,10,5,2,9] [] [] t138819 = true := by
  decide +kernel
def t138818 : CertTree := (.advance 8 10 t173521)
theorem t138818_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,0,5,2,9] [] [] t138818 = true := by
  dsimp only [t138818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173521_ok]
  decide +kernel
def t138817 : CertTree := (.conflictDup 1 3 8 10)
theorem t138817_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,0,5,2,9] [] [] t138817 = true := by
  decide +kernel
def t138816 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138816_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,0,5,2,9] [10] [] t138816 = true := by
  decide +kernel
def t138815 : CertTree := (.conflictDup 4 6 7 10)
theorem t138815_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,0,5,2,10] [] [] t138815 = true := by
  decide +kernel
def t138814 : CertTree := (.conflictDup 4 6 6 9)
theorem t138814_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,10,5,2,0] [] [] t138814 = true := by
  decide +kernel
def t138813 : CertTree := (.conflictDup 1 4 4 6)
theorem t138813_ok : checkTreeNode 11 72 11 [3,1,10,6,8,9,0,5,2,0] [] [] t138813 = true := by
  decide +kernel
def t138812 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138812_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,0,5,2,0] [10] [] t138812 = true := by
  decide +kernel
def t101407 : CertTree := (.conflictDup 0 3 8 10)
theorem t101407_ok : checkTreeNode 11 72 10 [7,1,3,0,5,0,0,6,9,2] [] [] t101407 = true := by
  decide +kernel
def t101406 : CertTree := (.branch false t140725 [(3,t140726),(5,t140727),(8,t140728)])
theorem t101406_ok : checkTreeNode 11 72 10 [7,1,3,0,5,0,9,6,0,2] [] [] t101406 = true := by
  dsimp only [t101406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140725_ok,t140726_ok,t140727_ok,t140728_ok]
  decide +kernel
def t101405 : CertTree := (.branch false t140721 [(3,t140722),(6,t140723),(8,t140724)])
theorem t101405_ok : checkTreeNode 11 72 10 [7,1,3,0,5,9,0,6,0,2] [] [] t101405 = true := by
  dsimp only [t101405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140721_ok,t140722_ok,t140723_ok,t140724_ok]
  decide +kernel
def t101404 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101404_ok : checkTreeNode 11 72 10 [7,1,3,9,5,0,0,6,0,2] [] [] t101404 = true := by
  decide +kernel
def t101403 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101403_ok : checkTreeNode 11 72 10 [7,1,3,0,5,0,0,6,0,2] [9] [] t101403 = true := by
  decide +kernel
def t101402 : CertTree := (.conflictDup 0 3 8 10)
theorem t101402_ok : checkTreeNode 11 72 10 [7,1,3,0,5,0,6,0,9,2] [] [] t101402 = true := by
  decide +kernel
def t101401 : CertTree := (.branch false t140717 [(3,t140718),(5,t140719),(8,t140720)])
theorem t101401_ok : checkTreeNode 11 72 10 [7,1,3,0,5,0,6,9,0,2] [] [] t101401 = true := by
  dsimp only [t101401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140717_ok,t140718_ok,t140719_ok,t140720_ok]
  decide +kernel
def t101400 : CertTree := (.branch false t140713 [(3,t140714),(7,t140715),(8,t140716)])
theorem t101400_ok : checkTreeNode 11 72 10 [7,1,3,0,5,9,6,0,0,2] [] [] t101400 = true := by
  dsimp only [t101400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140713_ok,t140714_ok,t140715_ok,t140716_ok]
  decide +kernel
def t101399 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101399_ok : checkTreeNode 11 72 10 [7,1,3,9,5,0,6,0,0,2] [] [] t101399 = true := by
  decide +kernel
def t101398 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101398_ok : checkTreeNode 11 72 10 [7,1,3,0,5,0,6,0,0,2] [9] [] t101398 = true := by
  decide +kernel
def t100029 : CertTree := (.conflictDup 5 7 7 10)
theorem t100029_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,9,5,2,8] [] [] t100029 = true := by
  decide +kernel
def t100028 : CertTree := (.conflictDup 4 6 7 10)
theorem t100028_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,0,5,2,8] [] [] t100028 = true := by
  decide +kernel
def t100027 : CertTree := (.advance 8 10 t138852)
theorem t100027_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,0,5,2,8] [] [] t100027 = true := by
  dsimp only [t100027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138852_ok]
  decide +kernel
def t100026 : CertTree := (.conflictDup 1 3 8 10)
theorem t100026_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,0,5,2,8] [] [] t100026 = true := by
  decide +kernel
def t100025 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t100025_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,0,5,2,8] [9] [] t100025 = true := by
  decide +kernel
def t100024 : CertTree := (.branch false t138848 [(2,t138849),(3,t138850),(6,t138851)])
theorem t100024_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,0,5,2,9] [] [] t100024 = true := by
  dsimp only [t100024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138848_ok,t138849_ok,t138850_ok,t138851_ok]
  decide +kernel
def t100023 : CertTree := (.conflictDup 4 6 6 8)
theorem t100023_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,9,5,2,0] [] [] t100023 = true := by
  decide +kernel
def t100022 : CertTree := (.branch false t138844 [(2,t138845),(6,t138846),(9,t138847)])
theorem t100022_ok : checkTreeNode 11 72 10 [3,1,0,9,8,6,0,5,2,0] [] [] t100022 = true := by
  dsimp only [t100022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138844_ok,t138845_ok,t138846_ok,t138847_ok]
  decide +kernel
def t100021 : CertTree := (.dual 10001 [(455,p 0x54a524529054939868841842082102),(227,p 0x54a52452904c839868841842082102),(454,p 0x2a529229482641cc34420c2104),(1591,p 0x15294914a40839c2908),(228,p 0x15294914a40739c2108),(227,p 0xa94a48a5202108)] [])
theorem t100021_ok : checkTreeNode 11 72 10 [3,1,9,0,8,6,0,5,2,0] [] [] t100021 = true := by
  decide +kernel
def t100020 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t100020_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,0,5,2,0] [9] [] t100020 = true := by
  decide +kernel
def t100019 : CertTree := (.branch false t138840 [(2,t138841),(4,t138842),(6,t138843)])
theorem t100019_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,0,5,2,9] [] [] t100019 = true := by
  dsimp only [t100019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138840_ok,t138841_ok,t138842_ok,t138843_ok]
  decide +kernel
def t100018 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t100018_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,9,5,2,0] [] [] t100018 = true := by
  decide +kernel
def t100017 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc24418820c2)] [])
theorem t100017_ok : checkTreeNode 11 72 10 [3,1,0,8,9,6,0,5,2,0] [] [] t100017 = true := by
  decide +kernel
def t100016 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t100016_ok : checkTreeNode 11 72 10 [3,1,9,8,0,6,0,5,2,0] [] [] t100016 = true := by
  decide +kernel
def t100015 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t100015_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,0,5,2,0] [9] [] t100015 = true := by
  decide +kernel
def t100014 : CertTree := (.branch false t138836 [(2,t138837),(3,t138838),(6,t138839)])
theorem t100014_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,0,5,2,9] [] [] t100014 = true := by
  dsimp only [t100014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138836_ok,t138837_ok,t138838_ok,t138839_ok]
  decide +kernel
def t100013 : CertTree := (.conflictDup 4 6 6 8)
theorem t100013_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,9,5,2,0] [] [] t100013 = true := by
  decide +kernel
def t100012 : CertTree := (.branch false t138832 [(2,t138833),(6,t138834),(9,t138835)])
theorem t100012_ok : checkTreeNode 11 72 10 [3,1,0,9,6,8,0,5,2,0] [] [] t100012 = true := by
  dsimp only [t100012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138832_ok,t138833_ok,t138834_ok,t138835_ok]
  decide +kernel
def t100011 : CertTree := (.dual 16 [(1,p 0xa94a48a520a92730939468c41852082902),(2,p 0x15294914a40939c2908),(1,p 0xa94a48a5202908),(3,p 0x5294)] [])
theorem t100011_ok : checkTreeNode 11 72 10 [3,1,9,0,6,8,0,5,2,0] [] [] t100011 = true := by
  decide +kernel
def t100010 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t100010_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,0,5,2,0] [9] [] t100010 = true := by
  decide +kernel
def t100009 : CertTree := (.branch false t138828 [(2,t138829),(5,t138830),(6,t138831)])
theorem t100009_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,0,5,2,9] [] [] t100009 = true := by
  dsimp only [t100009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138828_ok,t138829_ok,t138830_ok,t138831_ok]
  decide +kernel
def t100008 : CertTree := (.conflictDup 3 5 6 8)
theorem t100008_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,9,5,2,0] [] [] t100008 = true := by
  decide +kernel
def t100007 : CertTree := (.branch false t138824 [(2,t138825),(6,t138826),(9,t138827)])
theorem t100007_ok : checkTreeNode 11 72 10 [3,1,0,8,6,9,0,5,2,0] [] [] t100007 = true := by
  dsimp only [t100007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138824_ok,t138825_ok,t138826_ok,t138827_ok]
  decide +kernel
def t100006 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t100006_ok : checkTreeNode 11 72 10 [3,1,9,8,6,0,0,5,2,0] [] [] t100006 = true := by
  decide +kernel
def t100005 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t100005_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,0,5,2,0] [9] [] t100005 = true := by
  decide +kernel
def t100004 : CertTree := (.branch false t138820 [(2,t138821),(4,t138822),(6,t138823)])
theorem t100004_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,0,5,2,9] [] [] t100004 = true := by
  dsimp only [t100004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138820_ok,t138821_ok,t138822_ok,t138823_ok]
  decide +kernel
def t100003 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t100003_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,9,5,2,0] [] [] t100003 = true := by
  decide +kernel
def t100002 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc24418820c2)] [])
theorem t100002_ok : checkTreeNode 11 72 10 [3,1,0,6,9,8,0,5,2,0] [] [] t100002 = true := by
  decide +kernel
def t100001 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t100001_ok : checkTreeNode 11 72 10 [3,1,9,6,0,8,0,5,2,0] [] [] t100001 = true := by
  decide +kernel
def t100000 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t100000_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,0,5,2,0] [9] [] t100000 = true := by
  decide +kernel
def t99999 : CertTree := (.branch false t138816 [(2,t138817),(5,t138818),(6,t138819)])
theorem t99999_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,0,5,2,9] [] [] t99999 = true := by
  dsimp only [t99999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138816_ok,t138817_ok,t138818_ok,t138819_ok]
  decide +kernel
def t99998 : CertTree := (.conflictDup 3 5 6 8)
theorem t99998_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,9,5,2,0] [] [] t99998 = true := by
  decide +kernel
def t99997 : CertTree := (.branch false t138812 [(2,t138813),(6,t138814),(9,t138815)])
theorem t99997_ok : checkTreeNode 11 72 10 [3,1,0,6,8,9,0,5,2,0] [] [] t99997 = true := by
  dsimp only [t99997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138812_ok,t138813_ok,t138814_ok,t138815_ok]
  decide +kernel
def t99996 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t99996_ok : checkTreeNode 11 72 10 [3,1,9,6,8,0,0,5,2,0] [] [] t99996 = true := by
  decide +kernel
def t99995 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t99995_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,0,5,2,0] [9] [] t99995 = true := by
  decide +kernel
def t62546 : CertTree := (.dual 9 [(2,p 0x88e730b1083084107),(1,p 0x111ce6084207)] [])
theorem t62546_ok : checkTreeNode 11 72 9 [0,1,3,0,5,7,0,6,8,2] [] [] t62546 = true := by
  decide +kernel
def t62545 : CertTree := (.dual 10001 [(667,p 0x15292814938d14830a410b),(666,p 0x15292812938b14830a4107),(1334,p 0x149487),(666,p 0x3)] [])
theorem t62545_ok : checkTreeNode 11 72 9 [0,1,3,0,5,7,8,6,0,2] [] [] t62545 = true := by
  decide +kernel
def t62544 : CertTree := (.conflictDup 1 4 4 6)
theorem t62544_ok : checkTreeNode 11 72 9 [0,1,3,8,5,7,0,6,0,2] [] [] t62544 = true := by
  decide +kernel
def t62543 : CertTree := (.conflictDup 0 3 4 6)
theorem t62543_ok : checkTreeNode 11 72 9 [8,1,3,0,5,7,0,6,0,2] [] [] t62543 = true := by
  decide +kernel
def t62542 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t62542_ok : checkTreeNode 11 72 9 [0,1,3,0,5,7,0,6,0,2] [8] [] t62542 = true := by
  decide +kernel
def t62541 : CertTree := (.branch false t101403 [(3,t101404),(5,t101405),(6,t101406),(8,t101407)])
theorem t62541_ok : checkTreeNode 11 72 9 [7,1,3,0,5,0,0,6,0,2] [] [] t62541 = true := by
  dsimp only [t62541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101403_ok,t101404_ok,t101405_ok,t101406_ok,t101407_ok]
  decide +kernel
def t62540 : CertTree := (.dual 10001 [(667,p 0x890628d14830a410b),(666,p 0x78e628b14830a4107),(1334,p 0x68c6287),(666,p 0x3)] [])
theorem t62540_ok : checkTreeNode 11 72 9 [0,1,3,0,5,0,6,8,7,2] [] [] t62540 = true := by
  decide +kernel
def t62539 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t62539_ok : checkTreeNode 11 72 9 [0,1,3,0,5,8,6,0,7,2] [] [] t62539 = true := by
  decide +kernel
def t62538 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62538_ok : checkTreeNode 11 72 9 [0,1,3,8,5,0,6,0,7,2] [] [] t62538 = true := by
  decide +kernel
def t62537 : CertTree := (.conflictDup 0 2 8 10)
theorem t62537_ok : checkTreeNode 11 72 9 [8,1,3,0,5,0,6,0,7,2] [] [] t62537 = true := by
  decide +kernel
def t62536 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t62536_ok : checkTreeNode 11 72 9 [0,1,3,0,5,0,6,0,7,2] [8] [] t62536 = true := by
  decide +kernel
def t62535 : CertTree := (.branch false t101398 [(3,t101399),(5,t101400),(7,t101401),(8,t101402)])
theorem t62535_ok : checkTreeNode 11 72 9 [7,1,3,0,5,0,6,0,0,2] [] [] t62535 = true := by
  dsimp only [t62535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101398_ok,t101399_ok,t101400_ok,t101401_ok,t101402_ok]
  decide +kernel
def t61711 : CertTree := (.branch false t100025 [(2,t100026),(3,t100027),(4,t100028),(6,t100029)])
theorem t61711_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,5,2,8] [] [] t61711 = true := by
  dsimp only [t61711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100025_ok,t100026_ok,t100027_ok,t100028_ok,t100029_ok]
  decide +kernel
def t61710 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t61710_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,8,5,2,0] [] [] t61710 = true := by
  decide +kernel
def t61709 : CertTree := (.branch false t100020 [(2,t100021),(3,t100022),(6,t100023),(9,t100024)])
theorem t61709_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,0,5,2,0] [] [] t61709 = true := by
  dsimp only [t61709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100020_ok,t100021_ok,t100022_ok,t100023_ok,t100024_ok]
  decide +kernel
def t61708 : CertTree := (.branch false t100015 [(2,t100016),(4,t100017),(6,t100018),(9,t100019)])
theorem t61708_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,0,5,2,0] [] [] t61708 = true := by
  dsimp only [t61708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100015_ok,t100016_ok,t100017_ok,t100018_ok,t100019_ok]
  decide +kernel
def t61707 : CertTree := (.dual 10001 [(455,p 0x15294914a41524e61a68841842082102),(227,p 0x15294914a41320e61a68841842082102),(454,p 0xa94a48a520990730d34420c2104),(1591,p 0x54a524529020e71a2908),(228,p 0x54a52452901ce71a2108),(227,p 0x2a52922948162108)] [])
theorem t61707_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,0,5,2,0] [] [] t61707 = true := by
  decide +kernel
def t61706 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t61706_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,5,2,0] [8] [] t61706 = true := by
  decide +kernel
def t61705 : CertTree := (.dual 10000 [(3333,p 0x2668c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t61705_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,5,2,8] [] [] t61705 = true := by
  decide +kernel
def t61704 : CertTree := (.dual 3 [(1,p 0xa94a48a52078c628b1c318818c2)] [])
theorem t61704_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,8,5,2,0] [] [] t61704 = true := by
  decide +kernel
def t61703 : CertTree := (.branch false t100010 [(2,t100011),(3,t100012),(6,t100013),(9,t100014)])
theorem t61703_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,0,5,2,0] [] [] t61703 = true := by
  dsimp only [t61703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100010_ok,t100011_ok,t100012_ok,t100013_ok,t100014_ok]
  decide +kernel
def t61702 : CertTree := (.branch false t100005 [(2,t100006),(5,t100007),(6,t100008),(9,t100009)])
theorem t61702_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,0,5,2,0] [] [] t61702 = true := by
  dsimp only [t61702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100005_ok,t100006_ok,t100007_ok,t100008_ok,t100009_ok]
  decide +kernel
def t61701 : CertTree := (.dual 16 [(1,p 0x15294914a4154c931468c41852082902),(2,p 0x15294914a4133463142908),(1,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t61701_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,0,5,2,0] [] [] t61701 = true := by
  decide +kernel
def t61700 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t61700_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,5,2,0] [8] [] t61700 = true := by
  decide +kernel
def t61699 : CertTree := (.dual 5 [(1,p 0x2679a294824418818c2),(1,p 0x79a294a),(1,p 0x1a294a)] [])
theorem t61699_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,5,2,8] [] [] t61699 = true := by
  decide +kernel
def t61698 : CertTree := (.dual 3 [(1,p 0xa94a48a52079a29481c318818c2)] [])
theorem t61698_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,8,5,2,0] [] [] t61698 = true := by
  decide +kernel
def t61697 : CertTree := (.branch false t100000 [(2,t100001),(4,t100002),(6,t100003),(9,t100004)])
theorem t61697_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,0,5,2,0] [] [] t61697 = true := by
  dsimp only [t61697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100000_ok,t100001_ok,t100002_ok,t100003_ok,t100004_ok]
  decide +kernel
def t61696 : CertTree := (.branch false t99995 [(2,t99996),(5,t99997),(6,t99998),(9,t99999)])
theorem t61696_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,0,5,2,0] [] [] t61696 = true := by
  dsimp only [t61696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99995_ok,t99996_ok,t99997_ok,t99998_ok,t99999_ok]
  decide +kernel
def t61695 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t61695_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,0,5,2,0] [] [] t61695 = true := by
  decide +kernel
def t61694 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t61694_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,5,2,0] [8] [] t61694 = true := by
  decide +kernel
def t31924 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t31924_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,0,7,6,2] [] [] t31924 = true := by
  decide +kernel
def t31923 : CertTree := (.dual 10000 [(128,p 0x54a41ca94628f18830c410b),(1410,p 0x54a41c78e628b14830a4107),(2565,p 0xc6305)] [])
theorem t31923_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,7,0,6,2] [] [] t31923 = true := by
  decide +kernel
def t31922 : CertTree := (.dual 10004 [(286,p 0x55528e610728d18830c410b),(1143,p 0x5511ce60e728b14830a4107),(2571,p 0x88e7385)] [])
theorem t31922_ok : checkTreeNode 11 72 8 [0,1,3,0,5,7,0,0,6,2] [] [] t31922 = true := by
  decide +kernel
def t31921 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t31921_ok : checkTreeNode 11 72 8 [0,1,3,7,5,0,0,0,6,2] [] [] t31921 = true := by
  decide +kernel
def t31920 : CertTree := (.conflictDup 0 2 8 10)
theorem t31920_ok : checkTreeNode 11 72 8 [7,1,3,0,5,0,0,0,6,2] [] [] t31920 = true := by
  decide +kernel
def t31919 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t31919_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,0,0,6,2] [7] [] t31919 = true := by
  decide +kernel
def t31918 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t31918_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,0,6,7,2] [] [] t31918 = true := by
  decide +kernel
def t31917 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t31917_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,7,6,0,2] [] [] t31917 = true := by
  decide +kernel
def t31916 : CertTree := (.branch false t62542 [(0,t62543),(3,t62544),(6,t62545),(8,t62546)])
theorem t31916_ok : checkTreeNode 11 72 8 [0,1,3,0,5,7,0,6,0,2] [] [] t31916 = true := by
  dsimp only [t31916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62542_ok,t62543_ok,t62544_ok,t62545_ok,t62546_ok]
  decide +kernel
def t31915 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t31915_ok : checkTreeNode 11 72 8 [0,1,3,7,5,0,0,6,0,2] [] [] t31915 = true := by
  decide +kernel
def t31914 : CertTree := (.advance 0 2 t62541)
theorem t31914_ok : checkTreeNode 11 72 8 [7,1,3,0,5,0,0,6,0,2] [] [] t31914 = true := by
  dsimp only [t31914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62541_ok]
  decide +kernel
def t31913 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t31913_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,0,6,0,2] [7] [] t31913 = true := by
  decide +kernel
def t31912 : CertTree := (.branch false t62536 [(0,t62537),(3,t62538),(5,t62539),(7,t62540)])
theorem t31912_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,6,0,7,2] [] [] t31912 = true := by
  dsimp only [t31912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62536_ok,t62537_ok,t62538_ok,t62539_ok,t62540_ok]
  decide +kernel
def t31911 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t31911_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,6,7,0,2] [] [] t31911 = true := by
  decide +kernel
def t31910 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t31910_ok : checkTreeNode 11 72 8 [0,1,3,0,5,7,6,0,0,2] [] [] t31910 = true := by
  decide +kernel
def t31909 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t31909_ok : checkTreeNode 11 72 8 [0,1,3,7,5,0,6,0,0,2] [] [] t31909 = true := by
  decide +kernel
def t31908 : CertTree := (.advance 0 2 t62535)
theorem t31908_ok : checkTreeNode 11 72 8 [7,1,3,0,5,0,6,0,0,2] [] [] t31908 = true := by
  dsimp only [t31908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62535_ok]
  decide +kernel
def t31907 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t31907_ok : checkTreeNode 11 72 8 [0,1,3,0,5,0,6,0,0,2] [7] [] t31907 = true := by
  decide +kernel
def t31466 : CertTree := (.branch false t61706 [(2,t61707),(3,t61708),(4,t61709),(6,t61710),(9,t61711)])
theorem t31466_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,0,5,2,0] [] [] t31466 = true := by
  dsimp only [t31466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61706_ok,t61707_ok,t61708_ok,t61709_ok,t61710_ok,t61711_ok]
  decide +kernel
def t31465 : CertTree := (.branch false t61700 [(2,t61701),(3,t61702),(5,t61703),(6,t61704),(9,t61705)])
theorem t31465_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,0,5,2,0] [] [] t31465 = true := by
  dsimp only [t31465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61700_ok,t61701_ok,t61702_ok,t61703_ok,t61704_ok,t61705_ok]
  decide +kernel
def t31464 : CertTree := (.branch false t61694 [(2,t61695),(4,t61696),(5,t61697),(6,t61698),(9,t61699)])
theorem t31464_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,0,5,2,0] [] [] t31464 = true := by
  dsimp only [t31464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61694_ok,t61695_ok,t61696_ok,t61697_ok,t61698_ok,t61699_ok]
  decide +kernel
def t13364 : CertTree := (.branch false t31919 [(0,t31920),(3,t31921),(5,t31922),(6,t31923),(7,t31924)])
theorem t13364_ok : checkTreeNode 11 72 7 [0,1,3,0,5,0,0,0,6,2] [] [] t13364 = true := by
  dsimp only [t13364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31919_ok,t31920_ok,t31921_ok,t31922_ok,t31923_ok,t31924_ok]
  decide +kernel
def t13363 : CertTree := (.branch false t31913 [(0,t31914),(3,t31915),(5,t31916),(6,t31917),(8,t31918)])
theorem t13363_ok : checkTreeNode 11 72 7 [0,1,3,0,5,0,0,6,0,2] [] [] t13363 = true := by
  dsimp only [t13363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31913_ok,t31914_ok,t31915_ok,t31916_ok,t31917_ok,t31918_ok]
  decide +kernel
def t13362 : CertTree := (.branch false t31907 [(0,t31908),(3,t31909),(5,t31910),(7,t31911),(8,t31912)])
theorem t13362_ok : checkTreeNode 11 72 7 [0,1,3,0,5,0,6,0,0,2] [] [] t13362 = true := by
  dsimp only [t13362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31907_ok,t31908_ok,t31909_ok,t31910_ok,t31911_ok,t31912_ok]
  decide +kernel
def t13361 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t13361_ok : checkTreeNode 11 72 7 [0,1,3,0,5,6,0,0,0,2] [] [] t13361 = true := by
  decide +kernel
def t13360 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13360_ok : checkTreeNode 11 72 7 [0,1,3,6,5,0,0,0,0,2] [] [] t13360 = true := by
  decide +kernel
def t13359 : CertTree := (.dual 10003 [(1429,p 0x155513c731458a41852082102),(2142,p 0x2a89e318c),(2143,p 0x89e318c)] [])
theorem t13359_ok : checkTreeNode 11 72 7 [6,1,3,0,5,0,0,0,0,2] [] [] t13359 = true := by
  decide +kernel
def t13358 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t13358_ok : checkTreeNode 11 72 7 [0,1,3,0,5,0,0,0,0,2] [6] [] t13358 = true := by
  decide +kernel
def t13213 : CertTree := (.dual 1 [(1,p 0x79a59218c6)] [])
theorem t13213_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,5,2,6] [] [] t13213 = true := by
  decide +kernel
def t13212 : CertTree := (.dual 10000 [(833,p 0x2a5292294814a3933cd24418820c2),(834,p 0x15294914a40f34b1c318818c2),(833,p 0x15294914a40f2cb1c318818c2),(1667,p 0x294a162108)] [])
theorem t13212_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,6,5,2,0] [] [] t13212 = true := by
  decide +kernel
def t13211 : CertTree := (.advance 7 9 t31466)
theorem t13211_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,0,5,2,0] [] [] t13211 = true := by
  dsimp only [t13211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31466_ok]
  decide +kernel
def t13210 : CertTree := (.advance 7 9 t31465)
theorem t13210_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,0,5,2,0] [] [] t13210 = true := by
  dsimp only [t13210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31465_ok]
  decide +kernel
def t13209 : CertTree := (.advance 7 9 t31464)
theorem t13209_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,0,5,2,0] [] [] t13209 = true := by
  dsimp only [t13209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31464_ok]
  decide +kernel
def t13208 : CertTree := (.conflictDup 1 3 7 9)
theorem t13208_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,0,5,2,0] [] [] t13208 = true := by
  decide +kernel
def t13207 : CertTree := (.dual 30 [(1,p 0x54a524529055544f34518828c2),(2,p 0x54a52452905513cd2c418820c2),(2,p 0x54a52452903cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t13207_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,5,2,0] [6] [] t13207 = true := by
  decide +kernel
def t4327 : CertTree := (.branch false t13358 [(0,t13359),(3,t13360),(5,t13361),(6,t13362),(7,t13363),(8,t13364)])
theorem t4327_ok : checkTreeNode 11 72 6 [0,1,3,0,5,0,0,0,0,2] [] [] t4327 = true := by
  dsimp only [t4327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13358_ok,t13359_ok,t13360_ok,t13361_ok,t13362_ok,t13363_ok,t13364_ok]
  decide +kernel
def t4326 : CertTree := (.dual 10000 [(294,p 0x2aaaa8a2314818a30c510b),(588,p 0x2aaa689e294814a30a5109),(589,p 0x2aaa278c5287),(294,p 0x2a8a278c5287),(294,p 0x2a89e78c5287),(882,p 0x2a89e68a5287)] [])
theorem t4326_ok : checkTreeNode 11 72 6 [0,1,3,5,0,0,0,0,0,2] [] [] t4326 = true := by
  decide +kernel
def t4325 : CertTree := (.dual 1 [(1,p 0x2689e6962108)] [])
theorem t4325_ok : checkTreeNode 11 72 6 [5,1,3,0,0,0,0,0,0,2] [] [] t4325 = true := by
  decide +kernel
def t4324 : CertTree := (.dual 30 [(1,p 0x55555544f18830a410b),(2,p 0x5555513cd1483084109),(2,p 0xaaa79e68a4207),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t4324_ok : checkTreeNode 11 72 6 [0,1,3,0,0,0,0,0,0,2] [5] [] t4324 = true := by
  decide +kernel
def t4317 : CertTree := (.dual 1 [(1,p 0x2689e6962108)] [])
theorem t4317_ok : checkTreeNode 11 72 6 [3,1,5,0,0,0,0,0,0,2] [] [] t4317 = true := by
  decide +kernel
def t4316 : CertTree := (.dual 30 [(1,p 0x55555544f34518828c2),(2,p 0x5555513cd2c418820c2),(2,p 0x5553cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t4316_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,0,0,0,2] [5] [] t4316 = true := by
  decide +kernel
def t4250 : CertTree := (.branch false t13207 [(2,t13208),(3,t13209),(4,t13210),(5,t13211),(6,t13212),(9,t13213)])
theorem t4250_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,0,5,2,0] [] [] t4250 = true := by
  dsimp only [t4250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13207_ok,t13208_ok,t13209_ok,t13210_ok,t13211_ok,t13212_ok,t13213_ok]
  decide +kernel
end Pure11L72
