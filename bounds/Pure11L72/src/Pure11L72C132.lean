import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228815 : CertTree := (.conflictDup 3 6 7 9)
theorem t228815_ok : checkTreeNode 11 72 17 [1,9,5,7,13,4,2,16,8,3] [] [] t228815 = true := by
  decide +kernel
def t228814 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228814_ok : checkTreeNode 11 72 17 [1,9,5,7,13,4,2,0,8,3] [16] [] t228814 = true := by
  decide +kernel
def t226387 : CertTree := (.branch false t228814 [(7,t228815)])
theorem t226387_ok : checkTreeNode 11 72 16 [1,9,5,7,13,4,2,0,8,3] [] [] t226387 = true := by
  dsimp only [t226387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228814_ok,t228815_ok]
  decide +kernel
def t221547 : CertTree := (.conflictDup 2 4 7 9)
theorem t221547_ok : checkTreeNode 11 72 15 [1,10,7,12,9,4,2,14,5,3] [] [] t221547 = true := by
  decide +kernel
def t221546 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a)] [])
theorem t221546_ok : checkTreeNode 11 72 15 [1,10,7,12,9,4,2,0,5,3] [14] [] t221546 = true := by
  decide +kernel
def t221545 : CertTree := (.advance 0 3 t226387)
theorem t221545_ok : checkTreeNode 11 72 15 [1,9,5,7,13,4,2,0,8,3] [] [] t221545 = true := by
  dsimp only [t221545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226387_ok]
  decide +kernel
def t210461 : CertTree := (.branch false t221546 [(7,t221547)])
theorem t210461_ok : checkTreeNode 11 72 14 [1,10,7,12,9,4,2,0,5,3] [] [] t210461 = true := by
  dsimp only [t210461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221546_ok,t221547_ok]
  decide +kernel
def t210460 : CertTree := (.conflictDup 1 4 7 9)
theorem t210460_ok : checkTreeNode 11 72 14 [1,9,7,5,0,4,2,13,8,3] [] [] t210460 = true := by
  decide +kernel
def t210459 : CertTree := (.conflictDup 0 3 4 6)
theorem t210459_ok : checkTreeNode 11 72 14 [1,9,7,5,13,4,2,0,8,3] [] [] t210459 = true := by
  decide +kernel
def t210458 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210458_ok : checkTreeNode 11 72 14 [1,9,7,5,0,4,2,0,8,3] [13] [] t210458 = true := by
  decide +kernel
def t210457 : CertTree := (.conflictDup 1 4 7 9)
theorem t210457_ok : checkTreeNode 11 72 14 [1,9,5,7,0,4,2,13,8,3] [] [] t210457 = true := by
  decide +kernel
def t210456 : CertTree := (.advance 1 3 t221545)
theorem t210456_ok : checkTreeNode 11 72 14 [1,9,5,7,13,4,2,0,8,3] [] [] t210456 = true := by
  dsimp only [t210456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221545_ok]
  decide +kernel
def t210455 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210455_ok : checkTreeNode 11 72 14 [1,9,5,7,0,4,2,0,8,3] [13] [] t210455 = true := by
  decide +kernel
def t188845 : CertTree := (.conflictDup 3 6 7 10)
theorem t188845_ok : checkTreeNode 11 72 13 [1,0,10,9,7,4,2,12,5,3] [] [] t188845 = true := by
  decide +kernel
def t188844 : CertTree := (.conflictDup 0 2 4 7)
theorem t188844_ok : checkTreeNode 11 72 13 [1,12,10,9,7,4,2,0,5,3] [] [] t188844 = true := by
  decide +kernel
def t188843 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188843_ok : checkTreeNode 11 72 13 [1,0,10,9,7,4,2,0,5,3] [12] [] t188843 = true := by
  decide +kernel
def t188842 : CertTree := (.conflictDup 3 5 7 9)
theorem t188842_ok : checkTreeNode 11 72 13 [1,0,9,10,7,4,2,12,5,3] [] [] t188842 = true := by
  decide +kernel
def t188841 : CertTree := (.conflictDup 0 2 4 7)
theorem t188841_ok : checkTreeNode 11 72 13 [1,12,9,10,7,4,2,0,5,3] [] [] t188841 = true := by
  decide +kernel
def t188840 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188840_ok : checkTreeNode 11 72 13 [1,0,9,10,7,4,2,0,5,3] [12] [] t188840 = true := by
  decide +kernel
def t188839 : CertTree := (.conflictDup 3 6 7 10)
theorem t188839_ok : checkTreeNode 11 72 13 [1,10,0,7,9,4,2,12,5,3] [] [] t188839 = true := by
  decide +kernel
def t188838 : CertTree := (.conflictDup 1 3 3 7)
theorem t188838_ok : checkTreeNode 11 72 13 [1,10,12,7,9,4,2,0,5,3] [] [] t188838 = true := by
  decide +kernel
def t188837 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2)] [])
theorem t188837_ok : checkTreeNode 11 72 13 [1,10,0,7,9,4,2,0,5,3] [12] [] t188837 = true := by
  decide +kernel
def t188836 : CertTree := (.conflictDup 0 3 7 10)
theorem t188836_ok : checkTreeNode 11 72 13 [1,10,9,7,0,4,2,12,5,3] [] [] t188836 = true := by
  decide +kernel
def t188835 : CertTree := (.conflictDup 2 4 4 6)
theorem t188835_ok : checkTreeNode 11 72 13 [1,10,9,7,12,4,2,0,5,3] [] [] t188835 = true := by
  decide +kernel
def t188834 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188834_ok : checkTreeNode 11 72 13 [1,10,9,7,0,4,2,0,5,3] [12] [] t188834 = true := by
  decide +kernel
def t188833 : CertTree := (.conflictDup 4 7 7 9)
theorem t188833_ok : checkTreeNode 11 72 13 [1,9,0,7,11,4,2,12,5,3] [] [] t188833 = true := by
  decide +kernel
def t188832 : CertTree := (.conflictDup 0 3 3 6)
theorem t188832_ok : checkTreeNode 11 72 13 [1,9,12,7,11,4,2,0,5,3] [] [] t188832 = true := by
  decide +kernel
def t188831 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2)] [])
theorem t188831_ok : checkTreeNode 11 72 13 [1,9,0,7,11,4,2,0,5,3] [12] [] t188831 = true := by
  decide +kernel
def t188830 : CertTree := (.conflictDup 1 3 7 10)
theorem t188830_ok : checkTreeNode 11 72 13 [1,9,11,7,0,4,2,12,5,3] [] [] t188830 = true := by
  decide +kernel
def t188829 : CertTree := (.conflictDup 2 4 4 7)
theorem t188829_ok : checkTreeNode 11 72 13 [1,9,11,7,12,4,2,0,5,3] [] [] t188829 = true := by
  decide +kernel
def t188828 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188828_ok : checkTreeNode 11 72 13 [1,9,11,7,0,4,2,0,5,3] [12] [] t188828 = true := by
  decide +kernel
def t188827 : CertTree := (.conflictDup 1 3 7 9)
theorem t188827_ok : checkTreeNode 11 72 13 [1,10,7,0,9,4,2,12,5,3] [] [] t188827 = true := by
  decide +kernel
def t188826 : CertTree := (.advance 4 6 t210461)
theorem t188826_ok : checkTreeNode 11 72 13 [1,10,7,12,9,4,2,0,5,3] [] [] t188826 = true := by
  dsimp only [t188826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210461_ok]
  decide +kernel
def t188825 : CertTree := (.dual 9 [(1,p 0xa94838a41878a41842082102)] [])
theorem t188825_ok : checkTreeNode 11 72 13 [1,10,7,0,9,4,2,0,5,3] [12] [] t188825 = true := by
  decide +kernel
def t188824 : CertTree := (.conflictDup 1 3 7 9)
theorem t188824_ok : checkTreeNode 11 72 13 [1,10,7,9,0,4,2,12,5,3] [] [] t188824 = true := by
  decide +kernel
def t188823 : CertTree := (.conflictDup 0 3 4 7)
theorem t188823_ok : checkTreeNode 11 72 13 [1,10,7,9,12,4,2,0,5,3] [] [] t188823 = true := by
  decide +kernel
def t188822 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188822_ok : checkTreeNode 11 72 13 [1,10,7,9,0,4,2,0,5,3] [12] [] t188822 = true := by
  decide +kernel
def t188821 : CertTree := (.conflictDup 0 3 7 9)
theorem t188821_ok : checkTreeNode 11 72 13 [1,9,7,11,0,4,2,12,5,3] [] [] t188821 = true := by
  decide +kernel
def t188820 : CertTree := (.conflictDup 2 4 4 7)
theorem t188820_ok : checkTreeNode 11 72 13 [1,9,7,11,12,4,2,0,5,3] [] [] t188820 = true := by
  decide +kernel
def t188819 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188819_ok : checkTreeNode 11 72 13 [1,9,7,11,0,4,2,0,5,3] [12] [] t188819 = true := by
  decide +kernel
def t188818 : CertTree := (.conflictDup 3 7 7 10)
theorem t188818_ok : checkTreeNode 11 72 13 [1,8,0,5,11,4,2,12,7,3] [] [] t188818 = true := by
  decide +kernel
def t188817 : CertTree := (.conflictDup 2 4 4 7)
theorem t188817_ok : checkTreeNode 11 72 13 [1,8,12,5,11,4,2,0,7,3] [] [] t188817 = true := by
  decide +kernel
def t188816 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2)] [])
theorem t188816_ok : checkTreeNode 11 72 13 [1,8,0,5,11,4,2,0,7,3] [12] [] t188816 = true := by
  decide +kernel
def t188815 : CertTree := (.conflictDup 1 3 7 9)
theorem t188815_ok : checkTreeNode 11 72 13 [1,8,11,5,0,4,2,12,7,3] [] [] t188815 = true := by
  decide +kernel
def t188814 : CertTree := (.conflictDup 2 4 4 6)
theorem t188814_ok : checkTreeNode 11 72 13 [1,8,11,5,12,4,2,0,7,3] [] [] t188814 = true := by
  decide +kernel
def t188813 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188813_ok : checkTreeNode 11 72 13 [1,8,11,5,0,4,2,0,7,3] [12] [] t188813 = true := by
  decide +kernel
def t188812 : CertTree := (.branch false t210458 [(4,t210459),(7,t210460)])
theorem t188812_ok : checkTreeNode 11 72 13 [1,9,7,5,0,4,2,0,8,3] [] [] t188812 = true := by
  dsimp only [t188812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210458_ok,t210459_ok,t210460_ok]
  decide +kernel
def t188811 : CertTree := (.conflictDup 0 3 6 8)
theorem t188811_ok : checkTreeNode 11 72 13 [1,8,5,0,11,4,2,12,7,3] [] [] t188811 = true := by
  decide +kernel
def t188810 : CertTree := (.conflictDup 2 4 4 7)
theorem t188810_ok : checkTreeNode 11 72 13 [1,8,5,12,11,4,2,0,7,3] [] [] t188810 = true := by
  decide +kernel
def t188809 : CertTree := (.dual 9 [(1,p 0xa94838a41878a41842082102)] [])
theorem t188809_ok : checkTreeNode 11 72 13 [1,8,5,0,11,4,2,0,7,3] [12] [] t188809 = true := by
  decide +kernel
def t188808 : CertTree := (.conflictDup 1 4 6 10)
theorem t188808_ok : checkTreeNode 11 72 13 [1,8,5,11,0,4,2,12,7,3] [] [] t188808 = true := by
  decide +kernel
def t188807 : CertTree := (.conflictDup 2 4 4 6)
theorem t188807_ok : checkTreeNode 11 72 13 [1,8,5,11,12,4,2,0,7,3] [] [] t188807 = true := by
  decide +kernel
def t188806 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188806_ok : checkTreeNode 11 72 13 [1,8,5,11,0,4,2,0,7,3] [12] [] t188806 = true := by
  decide +kernel
def t188805 : CertTree := (.branch false t210455 [(4,t210456),(7,t210457)])
theorem t188805_ok : checkTreeNode 11 72 13 [1,9,5,7,0,4,2,0,8,3] [] [] t188805 = true := by
  dsimp only [t188805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210455_ok,t210456_ok,t210457_ok]
  decide +kernel
def t158487 : CertTree := (.branch false t188843 [(1,t188844),(7,t188845)])
theorem t158487_ok : checkTreeNode 11 72 12 [1,0,10,9,7,4,2,0,5,3] [] [] t158487 = true := by
  dsimp only [t158487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188843_ok,t188844_ok,t188845_ok]
  decide +kernel
def t158486 : CertTree := (.branch false t188840 [(1,t188841),(7,t188842)])
theorem t158486_ok : checkTreeNode 11 72 12 [1,0,9,10,7,4,2,0,5,3] [] [] t158486 = true := by
  dsimp only [t158486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188840_ok,t188841_ok,t188842_ok]
  decide +kernel
def t158485 : CertTree := (.conflictDup 3 5 7 9)
theorem t158485_ok : checkTreeNode 11 72 12 [1,0,10,7,9,4,2,11,5,3] [] [] t158485 = true := by
  decide +kernel
def t158484 : CertTree := (.conflictDup 0 3 3 7)
theorem t158484_ok : checkTreeNode 11 72 12 [1,11,10,7,9,4,2,0,5,3] [] [] t158484 = true := by
  decide +kernel
def t158483 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158483_ok : checkTreeNode 11 72 12 [1,0,10,7,9,4,2,0,5,3] [11] [] t158483 = true := by
  decide +kernel
def t158482 : CertTree := (.branch false t188837 [(2,t188838),(7,t188839)])
theorem t158482_ok : checkTreeNode 11 72 12 [1,10,0,7,9,4,2,0,5,3] [] [] t158482 = true := by
  dsimp only [t158482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188837_ok,t188838_ok,t188839_ok]
  decide +kernel
def t158481 : CertTree := (.branch false t188834 [(4,t188835),(7,t188836)])
theorem t158481_ok : checkTreeNode 11 72 12 [1,10,9,7,0,4,2,0,5,3] [] [] t158481 = true := by
  dsimp only [t158481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188834_ok,t188835_ok,t188836_ok]
  decide +kernel
def t158480 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t158480_ok : checkTreeNode 11 72 12 [1,9,0,7,0,4,2,11,5,3] [] [] t158480 = true := by
  decide +kernel
def t158479 : CertTree := (.branch false t188831 [(2,t188832),(7,t188833)])
theorem t158479_ok : checkTreeNode 11 72 12 [1,9,0,7,11,4,2,0,5,3] [] [] t158479 = true := by
  dsimp only [t158479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188831_ok,t188832_ok,t188833_ok]
  decide +kernel
def t158478 : CertTree := (.branch false t188828 [(4,t188829),(7,t188830)])
theorem t158478_ok : checkTreeNode 11 72 12 [1,9,11,7,0,4,2,0,5,3] [] [] t158478 = true := by
  dsimp only [t158478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188828_ok,t188829_ok,t188830_ok]
  decide +kernel
def t158477 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t158477_ok : checkTreeNode 11 72 12 [1,9,0,7,0,4,2,0,5,3] [11] [] t158477 = true := by
  decide +kernel
def t158476 : CertTree := (.conflictDup 3 5 7 10)
theorem t158476_ok : checkTreeNode 11 72 12 [1,0,7,10,9,4,2,11,5,3] [] [] t158476 = true := by
  decide +kernel
def t158475 : CertTree := (.conflictDup 0 3 3 5)
theorem t158475_ok : checkTreeNode 11 72 12 [1,11,7,10,9,4,2,0,5,3] [] [] t158475 = true := by
  decide +kernel
def t158474 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158474_ok : checkTreeNode 11 72 12 [1,0,7,10,9,4,2,0,5,3] [11] [] t158474 = true := by
  decide +kernel
def t158473 : CertTree := (.branch false t188825 [(3,t188826),(7,t188827)])
theorem t158473_ok : checkTreeNode 11 72 12 [1,10,7,0,9,4,2,0,5,3] [] [] t158473 = true := by
  dsimp only [t158473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188825_ok,t188826_ok,t188827_ok]
  decide +kernel
def t158472 : CertTree := (.branch false t188822 [(4,t188823),(7,t188824)])
theorem t158472_ok : checkTreeNode 11 72 12 [1,10,7,9,0,4,2,0,5,3] [] [] t158472 = true := by
  dsimp only [t158472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188822_ok,t188823_ok,t188824_ok]
  decide +kernel
def t158471 : CertTree := (.conflictDup 1 3 7 9)
theorem t158471_ok : checkTreeNode 11 72 12 [1,9,7,0,0,4,2,11,5,3] [] [] t158471 = true := by
  decide +kernel
def t158470 : CertTree := (.conflictDup 0 3 4 7)
theorem t158470_ok : checkTreeNode 11 72 12 [1,9,7,0,11,4,2,0,5,3] [] [] t158470 = true := by
  decide +kernel
def t158469 : CertTree := (.branch false t188819 [(4,t188820),(7,t188821)])
theorem t158469_ok : checkTreeNode 11 72 12 [1,9,7,11,0,4,2,0,5,3] [] [] t158469 = true := by
  dsimp only [t158469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188819_ok,t188820_ok,t188821_ok]
  decide +kernel
def t158468 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t158468_ok : checkTreeNode 11 72 12 [1,9,7,0,0,4,2,0,5,3] [11] [] t158468 = true := by
  decide +kernel
def t158467 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t158467_ok : checkTreeNode 11 72 12 [1,8,0,5,0,4,2,11,7,3] [] [] t158467 = true := by
  decide +kernel
def t158466 : CertTree := (.branch false t188816 [(2,t188817),(7,t188818)])
theorem t158466_ok : checkTreeNode 11 72 12 [1,8,0,5,11,4,2,0,7,3] [] [] t158466 = true := by
  dsimp only [t158466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188816_ok,t188817_ok,t188818_ok]
  decide +kernel
def t158465 : CertTree := (.branch false t188813 [(4,t188814),(7,t188815)])
theorem t158465_ok : checkTreeNode 11 72 12 [1,8,11,5,0,4,2,0,7,3] [] [] t158465 = true := by
  dsimp only [t158465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188813_ok,t188814_ok,t188815_ok]
  decide +kernel
def t158464 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t158464_ok : checkTreeNode 11 72 12 [1,8,0,5,0,4,2,0,7,3] [11] [] t158464 = true := by
  decide +kernel
def t158463 : CertTree := (.advance 2 4 t188812)
theorem t158463_ok : checkTreeNode 11 72 12 [1,9,7,5,0,4,2,0,8,3] [] [] t158463 = true := by
  dsimp only [t158463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188812_ok]
  decide +kernel
def t158462 : CertTree := (.conflictDup 6 8 8 10)
theorem t158462_ok : checkTreeNode 11 72 12 [1,8,7,5,0,4,2,11,10,3] [] [] t158462 = true := by
  decide +kernel
def t158461 : CertTree := (.conflictDup 1 3 4 6)
theorem t158461_ok : checkTreeNode 11 72 12 [1,8,7,5,11,4,2,0,10,3] [] [] t158461 = true := by
  decide +kernel
def t158460 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e3948),(1428,p 0x294a)] [])
theorem t158460_ok : checkTreeNode 11 72 12 [1,8,7,5,0,4,2,0,10,3] [11] [] t158460 = true := by
  decide +kernel
def t158459 : CertTree := (.dual 10002 [(1429,p 0x24418820c2),(1428,p 0x18c6)] [])
theorem t158459_ok : checkTreeNode 11 72 12 [1,7,0,5,10,4,2,11,9,3] [] [] t158459 = true := by
  decide +kernel
def t158458 : CertTree := (.conflictDup 2 4 4 7)
theorem t158458_ok : checkTreeNode 11 72 12 [1,7,11,5,10,4,2,0,9,3] [] [] t158458 = true := by
  decide +kernel
def t158457 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t158457_ok : checkTreeNode 11 72 12 [1,7,0,5,10,4,2,0,9,3] [11] [] t158457 = true := by
  decide +kernel
def t158456 : CertTree := (.conflictDup 0 4 7 10)
theorem t158456_ok : checkTreeNode 11 72 12 [1,7,10,5,0,4,2,11,9,3] [] [] t158456 = true := by
  decide +kernel
def t158455 : CertTree := (.conflictDup 1 3 4 7)
theorem t158455_ok : checkTreeNode 11 72 12 [1,7,10,5,11,4,2,0,9,3] [] [] t158455 = true := by
  decide +kernel
def t158454 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e3948),(1428,p 0x294a)] [])
theorem t158454_ok : checkTreeNode 11 72 12 [1,7,10,5,0,4,2,0,9,3] [11] [] t158454 = true := by
  decide +kernel
def t158453 : CertTree := (.conflictDup 6 8 8 10)
theorem t158453_ok : checkTreeNode 11 72 12 [1,7,9,5,0,4,2,11,10,3] [] [] t158453 = true := by
  decide +kernel
def t158452 : CertTree := (.conflictDup 0 3 4 7)
theorem t158452_ok : checkTreeNode 11 72 12 [1,7,9,5,11,4,2,0,10,3] [] [] t158452 = true := by
  decide +kernel
def t158451 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e3948),(1428,p 0x294a)] [])
theorem t158451_ok : checkTreeNode 11 72 12 [1,7,9,5,0,4,2,0,10,3] [11] [] t158451 = true := by
  decide +kernel
def t158450 : CertTree := (.conflictDup 1 3 6 8)
theorem t158450_ok : checkTreeNode 11 72 12 [1,8,5,0,0,4,2,11,7,3] [] [] t158450 = true := by
  decide +kernel
def t158449 : CertTree := (.branch false t188809 [(3,t188810),(7,t188811)])
theorem t158449_ok : checkTreeNode 11 72 12 [1,8,5,0,11,4,2,0,7,3] [] [] t158449 = true := by
  dsimp only [t158449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188809_ok,t188810_ok,t188811_ok]
  decide +kernel
def t158448 : CertTree := (.branch false t188806 [(4,t188807),(7,t188808)])
theorem t158448_ok : checkTreeNode 11 72 12 [1,8,5,11,0,4,2,0,7,3] [] [] t158448 = true := by
  dsimp only [t158448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188806_ok,t188807_ok,t188808_ok]
  decide +kernel
def t158447 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t158447_ok : checkTreeNode 11 72 12 [1,8,5,0,0,4,2,0,7,3] [11] [] t158447 = true := by
  decide +kernel
def t158446 : CertTree := (.advance 2 4 t188805)
theorem t158446_ok : checkTreeNode 11 72 12 [1,9,5,7,0,4,2,0,8,3] [] [] t158446 = true := by
  dsimp only [t158446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188805_ok]
  decide +kernel
def t121547 : CertTree := (.conflictDup 3 6 6 10)
theorem t121547_ok : checkTreeNode 11 72 11 [1,0,0,9,7,4,2,10,5,3] [] [] t121547 = true := by
  decide +kernel
def t121546 : CertTree := (.advance 4 6 t158487)
theorem t121546_ok : checkTreeNode 11 72 11 [1,0,10,9,7,4,2,0,5,3] [] [] t121546 = true := by
  dsimp only [t121546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158487_ok]
  decide +kernel
def t121545 : CertTree := (.conflictDup 0 2 4 6)
theorem t121545_ok : checkTreeNode 11 72 11 [1,10,0,9,7,4,2,0,5,3] [] [] t121545 = true := by
  decide +kernel
def t121544 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t121544_ok : checkTreeNode 11 72 11 [1,0,0,9,7,4,2,0,5,3] [10] [] t121544 = true := by
  decide +kernel
def t121543 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t121543_ok : checkTreeNode 11 72 11 [1,0,9,0,7,4,2,10,5,3] [] [] t121543 = true := by
  decide +kernel
def t121542 : CertTree := (.advance 4 6 t158486)
theorem t121542_ok : checkTreeNode 11 72 11 [1,0,9,10,7,4,2,0,5,3] [] [] t121542 = true := by
  dsimp only [t121542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158486_ok]
  decide +kernel
def t121541 : CertTree := (.conflictDup 0 2 4 6)
theorem t121541_ok : checkTreeNode 11 72 11 [1,10,9,0,7,4,2,0,5,3] [] [] t121541 = true := by
  decide +kernel
def t121540 : CertTree := (.dual 11 [(1,p 0x2a520e290610828f1883162882)] [])
theorem t121540_ok : checkTreeNode 11 72 11 [1,0,9,0,7,4,2,0,5,3] [10] [] t121540 = true := by
  decide +kernel
def t121539 : CertTree := (.conflictDup 4 7 7 9)
theorem t121539_ok : checkTreeNode 11 72 11 [1,0,0,7,9,4,2,10,5,3] [] [] t121539 = true := by
  decide +kernel
def t121538 : CertTree := (.branch false t158483 [(1,t158484),(7,t158485)])
theorem t121538_ok : checkTreeNode 11 72 11 [1,0,10,7,9,4,2,0,5,3] [] [] t121538 = true := by
  dsimp only [t121538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158483_ok,t158484_ok,t158485_ok]
  decide +kernel
def t121537 : CertTree := (.advance 0 2 t158482)
theorem t121537_ok : checkTreeNode 11 72 11 [1,10,0,7,9,4,2,0,5,3] [] [] t121537 = true := by
  dsimp only [t121537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158482_ok]
  decide +kernel
def t121536 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t121536_ok : checkTreeNode 11 72 11 [1,0,0,7,9,4,2,0,5,3] [10] [] t121536 = true := by
  decide +kernel
def t121535 : CertTree := (.conflictDup 2 4 5 8)
theorem t121535_ok : checkTreeNode 11 72 11 [1,0,9,7,0,4,2,10,5,3] [] [] t121535 = true := by
  decide +kernel
def t121534 : CertTree := (.conflictDup 2 4 4 7)
theorem t121534_ok : checkTreeNode 11 72 11 [1,0,9,7,10,4,2,0,5,3] [] [] t121534 = true := by
  decide +kernel
def t121533 : CertTree := (.advance 0 2 t158481)
theorem t121533_ok : checkTreeNode 11 72 11 [1,10,9,7,0,4,2,0,5,3] [] [] t121533 = true := by
  dsimp only [t121533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158481_ok]
  decide +kernel
def t121532 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t121532_ok : checkTreeNode 11 72 11 [1,0,9,7,0,4,2,0,5,3] [10] [] t121532 = true := by
  decide +kernel
def t121531 : CertTree := (.branch false t158477 [(2,t158478),(4,t158479),(7,t158480)])
theorem t121531_ok : checkTreeNode 11 72 11 [1,9,0,7,0,4,2,0,5,3] [] [] t121531 = true := by
  dsimp only [t121531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158477_ok,t158478_ok,t158479_ok,t158480_ok]
  decide +kernel
def t121530 : CertTree := (.conflictDup 4 7 7 9)
theorem t121530_ok : checkTreeNode 11 72 11 [1,0,7,0,9,4,2,10,5,3] [] [] t121530 = true := by
  decide +kernel
def t121529 : CertTree := (.branch false t158474 [(1,t158475),(7,t158476)])
theorem t121529_ok : checkTreeNode 11 72 11 [1,0,7,10,9,4,2,0,5,3] [] [] t121529 = true := by
  dsimp only [t121529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158474_ok,t158475_ok,t158476_ok]
  decide +kernel
def t121528 : CertTree := (.advance 0 2 t158473)
theorem t121528_ok : checkTreeNode 11 72 11 [1,10,7,0,9,4,2,0,5,3] [] [] t121528 = true := by
  dsimp only [t121528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158473_ok]
  decide +kernel
def t121527 : CertTree := (.dual 11 [(1,p 0x2a520e290610828f1883162882)] [])
theorem t121527_ok : checkTreeNode 11 72 11 [1,0,7,0,9,4,2,0,5,3] [10] [] t121527 = true := by
  decide +kernel
def t121526 : CertTree := (.conflictDup 2 4 5 8)
theorem t121526_ok : checkTreeNode 11 72 11 [1,0,7,9,0,4,2,10,5,3] [] [] t121526 = true := by
  decide +kernel
def t121525 : CertTree := (.conflictDup 2 4 4 7)
theorem t121525_ok : checkTreeNode 11 72 11 [1,0,7,9,10,4,2,0,5,3] [] [] t121525 = true := by
  decide +kernel
def t121524 : CertTree := (.advance 0 2 t158472)
theorem t121524_ok : checkTreeNode 11 72 11 [1,10,7,9,0,4,2,0,5,3] [] [] t121524 = true := by
  dsimp only [t121524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158472_ok]
  decide +kernel
def t121523 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t121523_ok : checkTreeNode 11 72 11 [1,0,7,9,0,4,2,0,5,3] [10] [] t121523 = true := by
  decide +kernel
def t121522 : CertTree := (.branch false t158468 [(3,t158469),(4,t158470),(7,t158471)])
theorem t121522_ok : checkTreeNode 11 72 11 [1,9,7,0,0,4,2,0,5,3] [] [] t121522 = true := by
  dsimp only [t121522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158468_ok,t158469_ok,t158470_ok,t158471_ok]
  decide +kernel
def t121521 : CertTree := (.branch false t158464 [(2,t158465),(4,t158466),(7,t158467)])
theorem t121521_ok : checkTreeNode 11 72 11 [1,8,0,5,0,4,2,0,7,3] [] [] t121521 = true := by
  dsimp only [t121521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158464_ok,t158465_ok,t158466_ok,t158467_ok]
  decide +kernel
def t121520 : CertTree := (.advance 8 10 t158463)
theorem t121520_ok : checkTreeNode 11 72 11 [1,9,7,5,0,4,2,0,8,3] [] [] t121520 = true := by
  dsimp only [t121520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158463_ok]
  decide +kernel
def t121519 : CertTree := (.branch false t158460 [(4,t158461),(7,t158462)])
theorem t121519_ok : checkTreeNode 11 72 11 [1,8,7,5,0,4,2,0,10,3] [] [] t121519 = true := by
  dsimp only [t121519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158460_ok,t158461_ok,t158462_ok]
  decide +kernel
def t121518 : CertTree := (.conflictDup 2 4 6 8)
theorem t121518_ok : checkTreeNode 11 72 11 [1,8,7,5,0,4,2,10,0,3] [] [] t121518 = true := by
  decide +kernel
def t121517 : CertTree := (.conflictDup 0 3 4 7)
theorem t121517_ok : checkTreeNode 11 72 11 [1,8,7,5,10,4,2,0,0,3] [] [] t121517 = true := by
  decide +kernel
def t121516 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t121516_ok : checkTreeNode 11 72 11 [1,8,7,5,0,4,2,0,0,3] [10] [] t121516 = true := by
  decide +kernel
def t121515 : CertTree := (.conflictDup 6 8 8 10)
theorem t121515_ok : checkTreeNode 11 72 11 [1,7,0,5,0,4,2,10,9,3] [] [] t121515 = true := by
  decide +kernel
def t121514 : CertTree := (.branch false t158457 [(2,t158458),(7,t158459)])
theorem t121514_ok : checkTreeNode 11 72 11 [1,7,0,5,10,4,2,0,9,3] [] [] t121514 = true := by
  dsimp only [t121514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158457_ok,t158458_ok,t158459_ok]
  decide +kernel
def t121513 : CertTree := (.branch false t158454 [(4,t158455),(7,t158456)])
theorem t121513_ok : checkTreeNode 11 72 11 [1,7,10,5,0,4,2,0,9,3] [] [] t121513 = true := by
  dsimp only [t121513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158454_ok,t158455_ok,t158456_ok]
  decide +kernel
def t121512 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t121512_ok : checkTreeNode 11 72 11 [1,7,0,5,0,4,2,0,9,3] [10] [] t121512 = true := by
  decide +kernel
def t121511 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t121511_ok : checkTreeNode 11 72 11 [1,7,0,5,0,4,2,9,10,3] [] [] t121511 = true := by
  decide +kernel
def t121510 : CertTree := (.conflictDup 3 5 5 8)
theorem t121510_ok : checkTreeNode 11 72 11 [1,7,0,5,10,4,2,9,0,3] [] [] t121510 = true := by
  decide +kernel
def t121509 : CertTree := (.conflictDup 2 4 5 8)
theorem t121509_ok : checkTreeNode 11 72 11 [1,7,10,5,0,4,2,9,0,3] [] [] t121509 = true := by
  decide +kernel
def t121508 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t121508_ok : checkTreeNode 11 72 11 [1,7,0,5,0,4,2,9,0,3] [10] [] t121508 = true := by
  decide +kernel
def t121507 : CertTree := (.conflictDup 4 6 8 10)
theorem t121507_ok : checkTreeNode 11 72 11 [1,7,0,5,9,4,2,0,10,3] [] [] t121507 = true := by
  decide +kernel
def t121506 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t121506_ok : checkTreeNode 11 72 11 [1,7,0,5,9,4,2,10,0,3] [] [] t121506 = true := by
  decide +kernel
def t121505 : CertTree := (.conflictDup 2 4 4 7)
theorem t121505_ok : checkTreeNode 11 72 11 [1,7,10,5,9,4,2,0,0,3] [] [] t121505 = true := by
  decide +kernel
def t121504 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t121504_ok : checkTreeNode 11 72 11 [1,7,0,5,9,4,2,0,0,3] [10] [] t121504 = true := by
  decide +kernel
def t121503 : CertTree := (.branch false t158451 [(4,t158452),(7,t158453)])
theorem t121503_ok : checkTreeNode 11 72 11 [1,7,9,5,0,4,2,0,10,3] [] [] t121503 = true := by
  dsimp only [t121503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158451_ok,t158452_ok,t158453_ok]
  decide +kernel
def t121502 : CertTree := (.conflictDup 1 3 5 8)
theorem t121502_ok : checkTreeNode 11 72 11 [1,7,9,5,0,4,2,10,0,3] [] [] t121502 = true := by
  decide +kernel
def t121501 : CertTree := (.conflictDup 1 3 4 7)
theorem t121501_ok : checkTreeNode 11 72 11 [1,7,9,5,10,4,2,0,0,3] [] [] t121501 = true := by
  decide +kernel
def t121500 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t121500_ok : checkTreeNode 11 72 11 [1,7,9,5,0,4,2,0,0,3] [10] [] t121500 = true := by
  decide +kernel
def t121499 : CertTree := (.branch false t158447 [(3,t158448),(4,t158449),(7,t158450)])
theorem t121499_ok : checkTreeNode 11 72 11 [1,8,5,0,0,4,2,0,7,3] [] [] t121499 = true := by
  dsimp only [t121499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158447_ok,t158448_ok,t158449_ok,t158450_ok]
  decide +kernel
def t121498 : CertTree := (.advance 8 10 t158446)
theorem t121498_ok : checkTreeNode 11 72 11 [1,9,5,7,0,4,2,0,8,3] [] [] t121498 = true := by
  dsimp only [t121498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158446_ok]
  decide +kernel
def t121497 : CertTree := (.conflictDup 1 3 8 10)
theorem t121497_ok : checkTreeNode 11 72 11 [1,8,5,7,0,4,2,0,10,3] [] [] t121497 = true := by
  decide +kernel
def t121496 : CertTree := (.conflictDup 2 4 6 8)
theorem t121496_ok : checkTreeNode 11 72 11 [1,8,5,7,0,4,2,10,0,3] [] [] t121496 = true := by
  decide +kernel
def t121495 : CertTree := (.conflictDup 0 3 4 6)
theorem t121495_ok : checkTreeNode 11 72 11 [1,8,5,7,10,4,2,0,0,3] [] [] t121495 = true := by
  decide +kernel
def t121494 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t121494_ok : checkTreeNode 11 72 11 [1,8,5,7,0,4,2,0,0,3] [10] [] t121494 = true := by
  decide +kernel
def t121493 : CertTree := (.conflictDup 0 3 8 10)
theorem t121493_ok : checkTreeNode 11 72 11 [1,7,5,9,0,4,2,0,10,3] [] [] t121493 = true := by
  decide +kernel
def t121492 : CertTree := (.conflictDup 1 3 6 8)
theorem t121492_ok : checkTreeNode 11 72 11 [1,7,5,9,0,4,2,10,0,3] [] [] t121492 = true := by
  decide +kernel
def t121491 : CertTree := (.conflictDup 2 4 4 6)
theorem t121491_ok : checkTreeNode 11 72 11 [1,7,5,9,10,4,2,0,0,3] [] [] t121491 = true := by
  decide +kernel
def t121490 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t121490_ok : checkTreeNode 11 72 11 [1,7,5,9,0,4,2,0,0,3] [10] [] t121490 = true := by
  decide +kernel
def t82918 : CertTree := (.conflictDup 4 6 6 8)
theorem t82918_ok : checkTreeNode 11 72 10 [1,0,0,0,7,4,2,9,5,3] [] [] t82918 = true := by
  decide +kernel
def t82917 : CertTree := (.branch false t121544 [(1,t121545),(2,t121546),(7,t121547)])
theorem t82917_ok : checkTreeNode 11 72 10 [1,0,0,9,7,4,2,0,5,3] [] [] t82917 = true := by
  dsimp only [t82917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121544_ok,t121545_ok,t121546_ok,t121547_ok]
  decide +kernel
def t82916 : CertTree := (.branch false t121540 [(1,t121541),(3,t121542),(7,t121543)])
theorem t82916_ok : checkTreeNode 11 72 10 [1,0,9,0,7,4,2,0,5,3] [] [] t82916 = true := by
  dsimp only [t82916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121540_ok,t121541_ok,t121542_ok,t121543_ok]
  decide +kernel
def t82915 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t82915_ok : checkTreeNode 11 72 10 [1,9,0,0,7,4,2,0,5,3] [] [] t82915 = true := by
  decide +kernel
def t82914 : CertTree := (.dual 8 [(1,p 0x2a520e21061a5922082),(1,p 0x21081238a1082)] [])
theorem t82914_ok : checkTreeNode 11 72 10 [1,0,0,0,7,4,2,0,5,3] [9] [] t82914 = true := by
  decide +kernel
def t82913 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c629048e1882)] [])
theorem t82913_ok : checkTreeNode 11 72 10 [1,0,0,7,0,4,2,9,5,3] [] [] t82913 = true := by
  decide +kernel
def t82912 : CertTree := (.branch false t121536 [(1,t121537),(2,t121538),(7,t121539)])
theorem t82912_ok : checkTreeNode 11 72 10 [1,0,0,7,9,4,2,0,5,3] [] [] t82912 = true := by
  dsimp only [t82912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121536_ok,t121537_ok,t121538_ok,t121539_ok]
  decide +kernel
def t82911 : CertTree := (.branch false t121532 [(1,t121533),(4,t121534),(7,t121535)])
theorem t82911_ok : checkTreeNode 11 72 10 [1,0,9,7,0,4,2,0,5,3] [] [] t82911 = true := by
  dsimp only [t82911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121532_ok,t121533_ok,t121534_ok,t121535_ok]
  decide +kernel
def t82910 : CertTree := (.advance 0 2 t121531)
theorem t82910_ok : checkTreeNode 11 72 10 [1,9,0,7,0,4,2,0,5,3] [] [] t82910 = true := by
  dsimp only [t82910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121531_ok]
  decide +kernel
def t82909 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t82909_ok : checkTreeNode 11 72 10 [1,0,0,7,0,4,2,0,5,3] [9] [] t82909 = true := by
  decide +kernel
def t82908 : CertTree := (.dual 10000 [(833,p 0x44d10830e1882),(1667,p 0x3c910830e1882)] [])
theorem t82908_ok : checkTreeNode 11 72 10 [1,0,7,0,0,4,2,9,5,3] [] [] t82908 = true := by
  decide +kernel
def t82907 : CertTree := (.branch false t121527 [(1,t121528),(3,t121529),(7,t121530)])
theorem t82907_ok : checkTreeNode 11 72 10 [1,0,7,0,9,4,2,0,5,3] [] [] t82907 = true := by
  dsimp only [t82907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121527_ok,t121528_ok,t121529_ok,t121530_ok]
  decide +kernel
def t82906 : CertTree := (.branch false t121523 [(1,t121524),(4,t121525),(7,t121526)])
theorem t82906_ok : checkTreeNode 11 72 10 [1,0,7,9,0,4,2,0,5,3] [] [] t82906 = true := by
  dsimp only [t82906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121523_ok,t121524_ok,t121525_ok,t121526_ok]
  decide +kernel
def t82905 : CertTree := (.advance 0 2 t121522)
theorem t82905_ok : checkTreeNode 11 72 10 [1,9,7,0,0,4,2,0,5,3] [] [] t82905 = true := by
  dsimp only [t82905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121522_ok]
  decide +kernel
def t82904 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cf1883122082),(682,p 0x4a1034910830e1882),(454,p 0x10840d10840a1082),(455,p 0x14a50a1082)] [])
theorem t82904_ok : checkTreeNode 11 72 10 [1,0,7,0,0,4,2,0,5,3] [9] [] t82904 = true := by
  decide +kernel
def t82903 : CertTree := (.conflictDup 3 7 7 10)
theorem t82903_ok : checkTreeNode 11 72 10 [1,0,0,5,8,4,2,9,7,3] [] [] t82903 = true := by
  decide +kernel
def t82902 : CertTree := (.conflictDup 2 4 4 7)
theorem t82902_ok : checkTreeNode 11 72 10 [1,0,9,5,8,4,2,0,7,3] [] [] t82902 = true := by
  decide +kernel
def t82901 : CertTree := (.conflictDup 0 2 8 10)
theorem t82901_ok : checkTreeNode 11 72 10 [1,9,0,5,8,4,2,0,7,3] [] [] t82901 = true := by
  decide +kernel
def t82900 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t82900_ok : checkTreeNode 11 72 10 [1,0,0,5,8,4,2,0,7,3] [9] [] t82900 = true := by
  decide +kernel
def t82899 : CertTree := (.dual 10002 [(556,p 0x1e394814a3122082),(555,p 0x1e314814a3122082),(556,p 0xf18a40e1882)] [])
theorem t82899_ok : checkTreeNode 11 72 10 [1,0,8,5,0,4,2,9,7,3] [] [] t82899 = true := by
  decide +kernel
def t82898 : CertTree := (.conflictDup 2 4 4 6)
theorem t82898_ok : checkTreeNode 11 72 10 [1,0,8,5,9,4,2,0,7,3] [] [] t82898 = true := by
  decide +kernel
def t82897 : CertTree := (.conflictDup 0 2 8 10)
theorem t82897_ok : checkTreeNode 11 72 10 [1,9,8,5,0,4,2,0,7,3] [] [] t82897 = true := by
  decide +kernel
def t82896 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t82896_ok : checkTreeNode 11 72 10 [1,0,8,5,0,4,2,0,7,3] [9] [] t82896 = true := by
  decide +kernel
def t82895 : CertTree := (.advance 8 10 t121521)
theorem t82895_ok : checkTreeNode 11 72 10 [1,8,0,5,0,4,2,0,7,3] [] [] t82895 = true := by
  dsimp only [t82895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121521_ok]
  decide +kernel
def t82894 : CertTree := (.conflictDup 6 8 8 10)
theorem t82894_ok : checkTreeNode 11 72 10 [1,0,7,5,0,4,2,9,8,3] [] [] t82894 = true := by
  decide +kernel
def t82893 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t82893_ok : checkTreeNode 11 72 10 [1,0,7,5,9,4,2,0,8,3] [] [] t82893 = true := by
  decide +kernel
def t82892 : CertTree := (.advance 0 2 t121520)
theorem t82892_ok : checkTreeNode 11 72 10 [1,9,7,5,0,4,2,0,8,3] [] [] t82892 = true := by
  dsimp only [t82892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121520_ok]
  decide +kernel
def t82891 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82891_ok : checkTreeNode 11 72 10 [1,0,7,5,0,4,2,0,8,3] [9] [] t82891 = true := by
  decide +kernel
def t82890 : CertTree := (.branch false t121516 [(4,t121517),(7,t121518),(8,t121519)])
theorem t82890_ok : checkTreeNode 11 72 10 [1,8,7,5,0,4,2,0,0,3] [] [] t82890 = true := by
  dsimp only [t82890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121516_ok,t121517_ok,t121518_ok,t121519_ok]
  decide +kernel
def t82889 : CertTree := (.branch false t121512 [(2,t121513),(4,t121514),(7,t121515)])
theorem t82889_ok : checkTreeNode 11 72 10 [1,7,0,5,0,4,2,0,9,3] [] [] t82889 = true := by
  dsimp only [t82889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121512_ok,t121513_ok,t121514_ok,t121515_ok]
  decide +kernel
def t82888 : CertTree := (.branch false t121508 [(2,t121509),(4,t121510),(8,t121511)])
theorem t82888_ok : checkTreeNode 11 72 10 [1,7,0,5,0,4,2,9,0,3] [] [] t82888 = true := by
  dsimp only [t82888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121508_ok,t121509_ok,t121510_ok,t121511_ok]
  decide +kernel
def t82887 : CertTree := (.branch false t121504 [(2,t121505),(7,t121506),(8,t121507)])
theorem t82887_ok : checkTreeNode 11 72 10 [1,7,0,5,9,4,2,0,0,3] [] [] t82887 = true := by
  dsimp only [t82887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121504_ok,t121505_ok,t121506_ok,t121507_ok]
  decide +kernel
def t82886 : CertTree := (.branch false t121500 [(4,t121501),(7,t121502),(8,t121503)])
theorem t82886_ok : checkTreeNode 11 72 10 [1,7,9,5,0,4,2,0,0,3] [] [] t82886 = true := by
  dsimp only [t82886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121500_ok,t121501_ok,t121502_ok,t121503_ok]
  decide +kernel
def t82885 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t82885_ok : checkTreeNode 11 72 10 [1,7,0,5,0,4,2,0,0,3] [9] [] t82885 = true := by
  decide +kernel
def t82884 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t82884_ok : checkTreeNode 11 72 10 [1,0,5,0,8,4,2,9,7,3] [] [] t82884 = true := by
  decide +kernel
def t82883 : CertTree := (.conflictDup 2 4 4 7)
theorem t82883_ok : checkTreeNode 11 72 10 [1,0,5,9,8,4,2,0,7,3] [] [] t82883 = true := by
  decide +kernel
def t82882 : CertTree := (.conflictDup 0 2 8 10)
theorem t82882_ok : checkTreeNode 11 72 10 [1,9,5,0,8,4,2,0,7,3] [] [] t82882 = true := by
  decide +kernel
def t82881 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t82881_ok : checkTreeNode 11 72 10 [1,0,5,0,8,4,2,0,7,3] [9] [] t82881 = true := by
  decide +kernel
def t82880 : CertTree := (.dual 10002 [(556,p 0x1e394814a3122082),(555,p 0x1e314814a3122082),(556,p 0xf18a40e1882)] [])
theorem t82880_ok : checkTreeNode 11 72 10 [1,0,5,8,0,4,2,9,7,3] [] [] t82880 = true := by
  decide +kernel
def t82879 : CertTree := (.conflictDup 2 4 4 6)
theorem t82879_ok : checkTreeNode 11 72 10 [1,0,5,8,9,4,2,0,7,3] [] [] t82879 = true := by
  decide +kernel
def t82878 : CertTree := (.conflictDup 0 2 8 10)
theorem t82878_ok : checkTreeNode 11 72 10 [1,9,5,8,0,4,2,0,7,3] [] [] t82878 = true := by
  decide +kernel
def t82877 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82877_ok : checkTreeNode 11 72 10 [1,0,5,8,0,4,2,0,7,3] [9] [] t82877 = true := by
  decide +kernel
def t82876 : CertTree := (.advance 8 10 t121499)
theorem t82876_ok : checkTreeNode 11 72 10 [1,8,5,0,0,4,2,0,7,3] [] [] t82876 = true := by
  dsimp only [t82876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121499_ok]
  decide +kernel
def t82875 : CertTree := (.conflictDup 6 8 8 10)
theorem t82875_ok : checkTreeNode 11 72 10 [1,0,5,7,0,4,2,9,8,3] [] [] t82875 = true := by
  decide +kernel
def t82874 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t82874_ok : checkTreeNode 11 72 10 [1,0,5,7,9,4,2,0,8,3] [] [] t82874 = true := by
  decide +kernel
def t82873 : CertTree := (.advance 0 2 t121498)
theorem t82873_ok : checkTreeNode 11 72 10 [1,9,5,7,0,4,2,0,8,3] [] [] t82873 = true := by
  dsimp only [t82873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121498_ok]
  decide +kernel
def t82872 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82872_ok : checkTreeNode 11 72 10 [1,0,5,7,0,4,2,0,8,3] [9] [] t82872 = true := by
  decide +kernel
def t82871 : CertTree := (.branch false t121494 [(4,t121495),(7,t121496),(8,t121497)])
theorem t82871_ok : checkTreeNode 11 72 10 [1,8,5,7,0,4,2,0,0,3] [] [] t82871 = true := by
  dsimp only [t82871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121494_ok,t121495_ok,t121496_ok,t121497_ok]
  decide +kernel
def t82870 : CertTree := (.conflictDup 1 3 8 10)
theorem t82870_ok : checkTreeNode 11 72 10 [1,7,5,0,0,4,2,0,9,3] [] [] t82870 = true := by
  decide +kernel
def t82869 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t82869_ok : checkTreeNode 11 72 10 [1,7,5,0,0,4,2,9,0,3] [] [] t82869 = true := by
  decide +kernel
def t82868 : CertTree := (.conflictDup 0 3 4 6)
theorem t82868_ok : checkTreeNode 11 72 10 [1,7,5,0,9,4,2,0,0,3] [] [] t82868 = true := by
  decide +kernel
def t82867 : CertTree := (.branch false t121490 [(4,t121491),(7,t121492),(8,t121493)])
theorem t82867_ok : checkTreeNode 11 72 10 [1,7,5,9,0,4,2,0,0,3] [] [] t82867 = true := by
  dsimp only [t82867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121490_ok,t121491_ok,t121492_ok,t121493_ok]
  decide +kernel
def t82866 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t82866_ok : checkTreeNode 11 72 10 [1,7,5,0,0,4,2,0,0,3] [9] [] t82866 = true := by
  decide +kernel
def t48965 : CertTree := (.branch false t82914 [(1,t82915),(2,t82916),(3,t82917),(7,t82918)])
theorem t48965_ok : checkTreeNode 11 72 9 [1,0,0,0,7,4,2,0,5,3] [] [] t48965 = true := by
  dsimp only [t48965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82914_ok,t82915_ok,t82916_ok,t82917_ok,t82918_ok]
  decide +kernel
def t48964 : CertTree := (.branch false t82909 [(1,t82910),(2,t82911),(4,t82912),(7,t82913)])
theorem t48964_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,2,0,5,3] [] [] t48964 = true := by
  dsimp only [t48964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82909_ok,t82910_ok,t82911_ok,t82912_ok,t82913_ok]
  decide +kernel
def t48963 : CertTree := (.branch false t82904 [(1,t82905),(3,t82906),(4,t82907),(7,t82908)])
theorem t48963_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,2,0,5,3] [] [] t48963 = true := by
  dsimp only [t48963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82904_ok,t82905_ok,t82906_ok,t82907_ok,t82908_ok]
  decide +kernel
def t48962 : CertTree := (.conflictDup 4 7 8 10)
theorem t48962_ok : checkTreeNode 11 72 9 [1,0,7,0,5,4,2,0,8,3] [] [] t48962 = true := by
  decide +kernel
def t48961 : CertTree := (.dual 10002 [(476,p 0x54a4a0524e29261292911c83162882),(953,p 0x15292814938b14830e1882),(1190,p 0xa1082)] [])
theorem t48961_ok : checkTreeNode 11 72 9 [1,0,7,0,5,4,2,8,0,3] [] [] t48961 = true := by
  decide +kernel
def t48960 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48960_ok : checkTreeNode 11 72 9 [1,0,7,8,5,4,2,0,0,3] [] [] t48960 = true := by
  decide +kernel
def t48959 : CertTree := (.conflictDup 0 2 4 6)
theorem t48959_ok : checkTreeNode 11 72 9 [1,8,7,0,5,4,2,0,0,3] [] [] t48959 = true := by
  decide +kernel
def t48958 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t48958_ok : checkTreeNode 11 72 9 [1,0,7,0,5,4,2,0,0,3] [8] [] t48958 = true := by
  decide +kernel
def t48957 : CertTree := (.conflictDup 6 8 8 10)
theorem t48957_ok : checkTreeNode 11 72 9 [1,0,0,5,0,4,2,8,7,3] [] [] t48957 = true := by
  decide +kernel
def t48956 : CertTree := (.branch false t82900 [(1,t82901),(2,t82902),(7,t82903)])
theorem t48956_ok : checkTreeNode 11 72 9 [1,0,0,5,8,4,2,0,7,3] [] [] t48956 = true := by
  dsimp only [t48956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82900_ok,t82901_ok,t82902_ok,t82903_ok]
  decide +kernel
def t48955 : CertTree := (.branch false t82896 [(1,t82897),(4,t82898),(7,t82899)])
theorem t48955_ok : checkTreeNode 11 72 9 [1,0,8,5,0,4,2,0,7,3] [] [] t48955 = true := by
  dsimp only [t48955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82896_ok,t82897_ok,t82898_ok,t82899_ok]
  decide +kernel
def t48954 : CertTree := (.advance 0 2 t82895)
theorem t48954_ok : checkTreeNode 11 72 9 [1,8,0,5,0,4,2,0,7,3] [] [] t48954 = true := by
  dsimp only [t48954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82895_ok]
  decide +kernel
def t48953 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t48953_ok : checkTreeNode 11 72 9 [1,0,0,5,0,4,2,0,7,3] [8] [] t48953 = true := by
  decide +kernel
def t48952 : CertTree := (.branch false t82891 [(1,t82892),(4,t82893),(7,t82894)])
theorem t48952_ok : checkTreeNode 11 72 9 [1,0,7,5,0,4,2,0,8,3] [] [] t48952 = true := by
  dsimp only [t48952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82891_ok,t82892_ok,t82893_ok,t82894_ok]
  decide +kernel
def t48951 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e292622394818a3122082),(556,p 0x29290a1082),(1111,p 0xa1082)] [])
theorem t48951_ok : checkTreeNode 11 72 9 [1,0,7,5,0,4,2,8,0,3] [] [] t48951 = true := by
  decide +kernel
def t48950 : CertTree := (.conflictDup 2 4 4 6)
theorem t48950_ok : checkTreeNode 11 72 9 [1,0,7,5,8,4,2,0,0,3] [] [] t48950 = true := by
  decide +kernel
def t48949 : CertTree := (.advance 0 2 t82890)
theorem t48949_ok : checkTreeNode 11 72 9 [1,8,7,5,0,4,2,0,0,3] [] [] t48949 = true := by
  dsimp only [t48949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82890_ok]
  decide +kernel
def t48948 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48948_ok : checkTreeNode 11 72 9 [1,0,7,5,0,4,2,0,0,3] [8] [] t48948 = true := by
  decide +kernel
def t48947 : CertTree := (.branch false t82885 [(2,t82886),(4,t82887),(7,t82888),(8,t82889)])
theorem t48947_ok : checkTreeNode 11 72 9 [1,7,0,5,0,4,2,0,0,3] [] [] t48947 = true := by
  dsimp only [t48947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82885_ok,t82886_ok,t82887_ok,t82888_ok,t82889_ok]
  decide +kernel
def t48946 : CertTree := (.conflictDup 6 8 8 10)
theorem t48946_ok : checkTreeNode 11 72 9 [1,0,5,0,0,4,2,8,7,3] [] [] t48946 = true := by
  decide +kernel
def t48945 : CertTree := (.branch false t82881 [(1,t82882),(3,t82883),(7,t82884)])
theorem t48945_ok : checkTreeNode 11 72 9 [1,0,5,0,8,4,2,0,7,3] [] [] t48945 = true := by
  dsimp only [t48945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82881_ok,t82882_ok,t82883_ok,t82884_ok]
  decide +kernel
def t48944 : CertTree := (.branch false t82877 [(1,t82878),(4,t82879),(7,t82880)])
theorem t48944_ok : checkTreeNode 11 72 9 [1,0,5,8,0,4,2,0,7,3] [] [] t48944 = true := by
  dsimp only [t48944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82877_ok,t82878_ok,t82879_ok,t82880_ok]
  decide +kernel
def t48943 : CertTree := (.advance 0 2 t82876)
theorem t48943_ok : checkTreeNode 11 72 9 [1,8,5,0,0,4,2,0,7,3] [] [] t48943 = true := by
  dsimp only [t48943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82876_ok]
  decide +kernel
def t48942 : CertTree := (.dual 10005 [(556,p 0x54a41c520c44f1c831a2082),(1111,p 0x4c841c420c3c91083121882)] [])
theorem t48942_ok : checkTreeNode 11 72 9 [1,0,5,0,0,4,2,0,7,3] [8] [] t48942 = true := by
  decide +kernel
def t48941 : CertTree := (.conflictDup 4 6 8 10)
theorem t48941_ok : checkTreeNode 11 72 9 [1,0,5,0,7,4,2,0,8,3] [] [] t48941 = true := by
  decide +kernel
def t48940 : CertTree := (.dual 40 [(1,p 0x54a4a0524e29261492911c83162882),(2,p 0x54a4a0524e29261492911c83122082),(5,p 0x525210840e1882)] [])
theorem t48940_ok : checkTreeNode 11 72 9 [1,0,5,0,7,4,2,8,0,3] [] [] t48940 = true := by
  decide +kernel
def t48939 : CertTree := (.conflictDup 2 4 4 7)
theorem t48939_ok : checkTreeNode 11 72 9 [1,0,5,8,7,4,2,0,0,3] [] [] t48939 = true := by
  decide +kernel
def t48938 : CertTree := (.conflictDup 1 3 4 7)
theorem t48938_ok : checkTreeNode 11 72 9 [1,8,5,0,7,4,2,0,0,3] [] [] t48938 = true := by
  decide +kernel
def t48937 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t48937_ok : checkTreeNode 11 72 9 [1,0,5,0,7,4,2,0,0,3] [8] [] t48937 = true := by
  decide +kernel
def t48936 : CertTree := (.branch false t82872 [(1,t82873),(4,t82874),(7,t82875)])
theorem t48936_ok : checkTreeNode 11 72 9 [1,0,5,7,0,4,2,0,8,3] [] [] t48936 = true := by
  dsimp only [t48936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82872_ok,t82873_ok,t82874_ok,t82875_ok]
  decide +kernel
def t48935 : CertTree := (.dual 10 [(1,p 0x54a4a0524e292622394818a3122082),(1,p 0x525214a50e1882)] [])
theorem t48935_ok : checkTreeNode 11 72 9 [1,0,5,7,0,4,2,8,0,3] [] [] t48935 = true := by
  decide +kernel
def t48934 : CertTree := (.conflictDup 2 4 4 6)
theorem t48934_ok : checkTreeNode 11 72 9 [1,0,5,7,8,4,2,0,0,3] [] [] t48934 = true := by
  decide +kernel
def t48933 : CertTree := (.advance 0 2 t82871)
theorem t48933_ok : checkTreeNode 11 72 9 [1,8,5,7,0,4,2,0,0,3] [] [] t48933 = true := by
  dsimp only [t48933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82871_ok]
  decide +kernel
def t48932 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48932_ok : checkTreeNode 11 72 9 [1,0,5,7,0,4,2,0,0,3] [8] [] t48932 = true := by
  decide +kernel
def t48931 : CertTree := (.branch false t82866 [(3,t82867),(4,t82868),(7,t82869),(8,t82870)])
theorem t48931_ok : checkTreeNode 11 72 9 [1,7,5,0,0,4,2,0,0,3] [] [] t48931 = true := by
  dsimp only [t48931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82866_ok,t82867_ok,t82868_ok,t82869_ok,t82870_ok]
  decide +kernel
def t24814 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t24814_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,2,7,5,3] [] [] t24814 = true := by
  decide +kernel
def t24813 : CertTree := (.advance 8 10 t48965)
theorem t24813_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,2,0,5,3] [] [] t24813 = true := by
  dsimp only [t24813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48965_ok]
  decide +kernel
def t24812 : CertTree := (.advance 8 10 t48964)
theorem t24812_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,2,0,5,3] [] [] t24812 = true := by
  dsimp only [t24812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48964_ok]
  decide +kernel
def t24811 : CertTree := (.advance 8 10 t48963)
theorem t24811_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,2,0,5,3] [] [] t24811 = true := by
  dsimp only [t24811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48963_ok]
  decide +kernel
def t24810 : CertTree := (.conflictDup 0 2 8 10)
theorem t24810_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,2,0,5,3] [] [] t24810 = true := by
  decide +kernel
def t24809 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t24809_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,2,0,5,3] [7] [] t24809 = true := by
  decide +kernel
def t24808 : CertTree := (.dual 9998 [(714,p 0x54a41c520c29051e7922082),(1429,p 0x21081238a1082),(1428,p 0x1238a1082),(715,p 0x18c6)] [])
theorem t24808_ok : checkTreeNode 11 72 8 [1,0,0,0,5,4,2,0,7,3] [] [] t24808 = true := by
  decide +kernel
def t24807 : CertTree := (.conflictDup 4 6 6 8)
theorem t24807_ok : checkTreeNode 11 72 8 [1,0,0,0,5,4,2,7,0,3] [] [] t24807 = true := by
  decide +kernel
def t24806 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t24806_ok : checkTreeNode 11 72 8 [1,0,0,7,5,4,2,0,0,3] [] [] t24806 = true := by
  decide +kernel
def t24805 : CertTree := (.branch false t48958 [(1,t48959),(3,t48960),(7,t48961),(8,t48962)])
theorem t24805_ok : checkTreeNode 11 72 8 [1,0,7,0,5,4,2,0,0,3] [] [] t24805 = true := by
  dsimp only [t24805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48958_ok,t48959_ok,t48960_ok,t48961_ok,t48962_ok]
  decide +kernel
def t24804 : CertTree := (.dual 9999 [(357,p 0xaaa520e29061482913c718838c2),(714,p 0x2a890838b1c318818c2),(1965,p 0x55121071218c6),(535,p 0x29291218c6)] [])
theorem t24804_ok : checkTreeNode 11 72 8 [1,7,0,0,5,4,2,0,0,3] [] [] t24804 = true := by
  decide +kernel
def t24803 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t24803_ok : checkTreeNode 11 72 8 [1,0,0,0,5,4,2,0,0,3] [7] [] t24803 = true := by
  decide +kernel
def t24802 : CertTree := (.branch false t48953 [(1,t48954),(2,t48955),(4,t48956),(7,t48957)])
theorem t24802_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,2,0,7,3] [] [] t24802 = true := by
  dsimp only [t24802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48953_ok,t48954_ok,t48955_ok,t48956_ok,t48957_ok]
  decide +kernel
def t24801 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t24801_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,2,7,0,3] [] [] t24801 = true := by
  decide +kernel
def t24800 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t24800_ok : checkTreeNode 11 72 8 [1,0,0,5,7,4,2,0,0,3] [] [] t24800 = true := by
  decide +kernel
def t24799 : CertTree := (.branch false t48948 [(1,t48949),(4,t48950),(7,t48951),(8,t48952)])
theorem t24799_ok : checkTreeNode 11 72 8 [1,0,7,5,0,4,2,0,0,3] [] [] t24799 = true := by
  dsimp only [t24799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48948_ok,t48949_ok,t48950_ok,t48951_ok,t48952_ok]
  decide +kernel
def t24798 : CertTree := (.advance 0 2 t48947)
theorem t24798_ok : checkTreeNode 11 72 8 [1,7,0,5,0,4,2,0,0,3] [] [] t24798 = true := by
  dsimp only [t24798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48947_ok]
  decide +kernel
def t24797 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t24797_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,2,0,0,3] [7] [] t24797 = true := by
  decide +kernel
def t24796 : CertTree := (.branch false t48942 [(1,t48943),(3,t48944),(4,t48945),(7,t48946)])
theorem t24796_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,2,0,7,3] [] [] t24796 = true := by
  dsimp only [t24796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48942_ok,t48943_ok,t48944_ok,t48945_ok,t48946_ok]
  decide +kernel
def t24795 : CertTree := (.dual 20 [(2,p 0xa94940a49c524c44f1483122082),(1,p 0x52523c910830e1882),(1,p 0x52522c910830e1882)] [])
theorem t24795_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,2,7,0,3] [] [] t24795 = true := by
  decide +kernel
def t24794 : CertTree := (.branch false t48937 [(1,t48938),(3,t48939),(7,t48940),(8,t48941)])
theorem t24794_ok : checkTreeNode 11 72 8 [1,0,5,0,7,4,2,0,0,3] [] [] t24794 = true := by
  dsimp only [t24794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48937_ok,t48938_ok,t48939_ok,t48940_ok,t48941_ok]
  decide +kernel
def t24793 : CertTree := (.branch false t48932 [(1,t48933),(4,t48934),(7,t48935),(8,t48936)])
theorem t24793_ok : checkTreeNode 11 72 8 [1,0,5,7,0,4,2,0,0,3] [] [] t24793 = true := by
  dsimp only [t24793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48932_ok,t48933_ok,t48934_ok,t48935_ok,t48936_ok]
  decide +kernel
def t24792 : CertTree := (.advance 0 2 t48931)
theorem t24792_ok : checkTreeNode 11 72 8 [1,7,5,0,0,4,2,0,0,3] [] [] t24792 = true := by
  dsimp only [t24792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48931_ok]
  decide +kernel
def t24791 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c831a2082),(1111,p 0x154c841c420c3c91083121882)] [])
theorem t24791_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,2,0,0,3] [7] [] t24791 = true := by
  decide +kernel
def t9988 : CertTree := (.branch false t24809 [(1,t24810),(2,t24811),(3,t24812),(4,t24813),(7,t24814)])
theorem t9988_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,2,0,5,3] [] [] t9988 = true := by
  dsimp only [t9988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24809_ok,t24810_ok,t24811_ok,t24812_ok,t24813_ok,t24814_ok]
  decide +kernel
def t9987 : CertTree := (.branch false t24803 [(1,t24804),(2,t24805),(3,t24806),(7,t24807),(8,t24808)])
theorem t9987_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,2,0,0,3] [] [] t9987 = true := by
  dsimp only [t9987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24803_ok,t24804_ok,t24805_ok,t24806_ok,t24807_ok,t24808_ok]
  decide +kernel
def t9986 : CertTree := (.branch false t24797 [(1,t24798),(2,t24799),(4,t24800),(7,t24801),(8,t24802)])
theorem t9986_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,2,0,0,3] [] [] t9986 = true := by
  dsimp only [t9986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24797_ok,t24798_ok,t24799_ok,t24800_ok,t24801_ok,t24802_ok]
  decide +kernel
def t9985 : CertTree := (.branch false t24791 [(1,t24792),(3,t24793),(4,t24794),(7,t24795),(8,t24796)])
theorem t9985_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,2,0,0,3] [] [] t9985 = true := by
  dsimp only [t9985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24791_ok,t24792_ok,t24793_ok,t24794_ok,t24795_ok,t24796_ok]
  decide +kernel
def t3089 : CertTree := (.advance 5 7 t9988)
theorem t3089_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,2,0,5,3] [] [] t3089 = true := by
  dsimp only [t3089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9988_ok]
  decide +kernel
def t3088 : CertTree := (.dual 10001 [(435,p 0x15292814938a4988a26922082),(652,p 0x15292814938a49889a4922082),(435,p 0x5494a069248e1882),(869,p 0x59238a1082)] [])
theorem t3088_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,2,5,0,3] [] [] t3088 = true := by
  decide +kernel
def t3087 : CertTree := (.advance 5 7 t9987)
theorem t3087_ok : checkTreeNode 11 72 6 [1,0,0,0,5,4,2,0,0,3] [] [] t3087 = true := by
  dsimp only [t3087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9987_ok]
  decide +kernel
def t3086 : CertTree := (.advance 5 7 t9986)
theorem t3086_ok : checkTreeNode 11 72 6 [1,0,0,5,0,4,2,0,0,3] [] [] t3086 = true := by
  dsimp only [t3086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9986_ok]
  decide +kernel
def t3085 : CertTree := (.advance 5 7 t9985)
theorem t3085_ok : checkTreeNode 11 72 6 [1,0,5,0,0,4,2,0,0,3] [] [] t3085 = true := by
  dsimp only [t3085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9985_ok]
  decide +kernel
def t3084 : CertTree := (.conflictDup 0 2 5 7)
theorem t3084_ok : checkTreeNode 11 72 6 [1,5,0,0,0,4,2,0,0,3] [] [] t3084 = true := by
  decide +kernel
def t3083 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e6962882),(2,p 0x2aa94838841879a5922082),(2,p 0x54a42069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t3083_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,2,0,0,3] [5] [] t3083 = true := by
  decide +kernel
def t673 : CertTree := (.branch false t3083 [(1,t3084),(2,t3085),(3,t3086),(4,t3087),(7,t3088),(8,t3089)])
theorem t673_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,2,0,0,3] [] [] t673 = true := by
  dsimp only [t673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3083_ok,t3084_ok,t3085_ok,t3086_ok,t3087_ok,t3088_ok,t3089_ok]
  decide +kernel
end Pure11L72
