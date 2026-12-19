import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228573 : CertTree := (.conflictDup 1 4 7 10)
theorem t228573_ok : checkTreeNode 11 72 17 [1,4,16,2,9,6,8,12,7,3] [13] [] t228573 = true := by
  decide +kernel
def t228572 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228572_ok : checkTreeNode 11 72 17 [1,4,0,2,9,6,8,12,7,3] [16,13] [] t228572 = true := by
  decide +kernel
def t226014 : CertTree := (.branch false t228572 [(2,t228573)])
theorem t226014_ok : checkTreeNode 11 72 16 [1,4,0,2,9,6,8,12,7,3] [13] [] t226014 = true := by
  dsimp only [t226014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228572_ok,t228573_ok]
  decide +kernel
def t220691 : CertTree := (.advance 4 6 t226014)
theorem t220691_ok : checkTreeNode 11 72 15 [1,4,0,2,9,6,8,12,7,3] [13] [] t220691 = true := by
  dsimp only [t220691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226014_ok]
  decide +kernel
def t220690 : CertTree := (.conflictDup 2 5 7 10)
theorem t220690_ok : checkTreeNode 11 72 15 [1,4,14,2,6,7,11,10,9,3] [] [] t220690 = true := by
  decide +kernel
def t220689 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220689_ok : checkTreeNode 11 72 15 [1,4,0,2,6,7,11,10,9,3] [14] [] t220689 = true := by
  decide +kernel
def t208560 : CertTree := (.conflictDup 1 4 7 9)
theorem t208560_ok : checkTreeNode 11 72 14 [1,4,13,2,9,6,8,12,7,3] [] [] t208560 = true := by
  decide +kernel
def t208559 : CertTree := (.advance 5 7 t220691)
theorem t208559_ok : checkTreeNode 11 72 14 [1,4,0,2,9,6,8,12,7,3] [13] [] t208559 = true := by
  dsimp only [t208559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220691_ok]
  decide +kernel
def t208558 : CertTree := (.conflictDup 4 7 7 10)
theorem t208558_ok : checkTreeNode 11 72 14 [1,4,0,2,9,6,8,13,7,3] [12] [] t208558 = true := by
  decide +kernel
def t208557 : CertTree := (.conflictDup 2 4 4 6)
theorem t208557_ok : checkTreeNode 11 72 14 [1,4,13,2,9,6,8,0,7,3] [12] [] t208557 = true := by
  decide +kernel
def t208556 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208556_ok : checkTreeNode 11 72 14 [1,4,0,2,9,6,8,0,7,3] [13,12] [] t208556 = true := by
  decide +kernel
def t208555 : CertTree := (.conflictDup 1 4 7 9)
theorem t208555_ok : checkTreeNode 11 72 14 [1,4,13,2,6,9,11,12,7,3] [] [] t208555 = true := by
  decide +kernel
def t208554 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t208554_ok : checkTreeNode 11 72 14 [1,4,0,2,6,9,11,12,7,3] [13] [] t208554 = true := by
  decide +kernel
def t208553 : CertTree := (.branch false t220689 [(2,t220690)])
theorem t208553_ok : checkTreeNode 11 72 14 [1,4,0,2,6,7,11,10,9,3] [] [] t208553 = true := by
  dsimp only [t208553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220689_ok,t220690_ok]
  decide +kernel
def t185592 : CertTree := (.branch false t208559 [(2,t208560)])
theorem t185592_ok : checkTreeNode 11 72 13 [1,4,0,2,9,6,8,12,7,3] [] [] t185592 = true := by
  dsimp only [t185592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208559_ok,t208560_ok]
  decide +kernel
def t185591 : CertTree := (.conflictDup 2 4 5 7)
theorem t185591_ok : checkTreeNode 11 72 13 [1,4,12,2,9,6,8,0,7,3] [] [] t185591 = true := by
  decide +kernel
def t185590 : CertTree := (.branch false t208556 [(2,t208557),(7,t208558)])
theorem t185590_ok : checkTreeNode 11 72 13 [1,4,0,2,9,6,8,0,7,3] [12] [] t185590 = true := by
  dsimp only [t185590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208556_ok,t208557_ok,t208558_ok]
  decide +kernel
def t185589 : CertTree := (.conflictDup 5 7 7 9)
theorem t185589_ok : checkTreeNode 11 72 13 [1,4,0,2,7,6,12,10,8,3] [] [] t185589 = true := by
  decide +kernel
def t185588 : CertTree := (.conflictDup 2 5 7 10)
theorem t185588_ok : checkTreeNode 11 72 13 [1,4,12,2,7,6,0,10,8,3] [] [] t185588 = true := by
  decide +kernel
def t185587 : CertTree := (.dual 10002 [(370,p 0xa92730839441c834618830c2),(618,p 0xa90730739439c82c518828c2),(987,p 0x39ce)] [])
theorem t185587_ok : checkTreeNode 11 72 13 [1,4,0,2,7,6,0,10,8,3] [12] [] t185587 = true := by
  decide +kernel
def t185586 : CertTree := (.conflictDup 4 7 7 10)
theorem t185586_ok : checkTreeNode 11 72 13 [1,4,0,2,7,6,10,12,8,3] [] [] t185586 = true := by
  decide +kernel
def t185585 : CertTree := (.conflictDup 1 3 5 7)
theorem t185585_ok : checkTreeNode 11 72 13 [1,4,12,2,7,6,10,0,8,3] [] [] t185585 = true := by
  decide +kernel
def t185584 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185584_ok : checkTreeNode 11 72 13 [1,4,0,2,7,6,10,0,8,3] [12] [] t185584 = true := by
  decide +kernel
def t185583 : CertTree := (.conflictDup 2 4 8 10)
theorem t185583_ok : checkTreeNode 11 72 13 [1,4,12,2,7,6,10,8,11,3] [] [] t185583 = true := by
  decide +kernel
def t185582 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185582_ok : checkTreeNode 11 72 13 [1,4,0,2,7,6,10,8,11,3] [12] [] t185582 = true := by
  decide +kernel
def t185581 : CertTree := (.conflictDup 3 6 6 8)
theorem t185581_ok : checkTreeNode 11 72 13 [1,4,0,2,6,12,11,9,7,3] [] [] t185581 = true := by
  decide +kernel
def t185580 : CertTree := (.conflictDup 0 4 7 10)
theorem t185580_ok : checkTreeNode 11 72 13 [1,4,12,2,6,0,11,9,7,3] [] [] t185580 = true := by
  decide +kernel
def t185579 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t185579_ok : checkTreeNode 11 72 13 [1,4,0,2,6,0,11,9,7,3] [12] [] t185579 = true := by
  decide +kernel
def t185578 : CertTree := (.conflictDup 5 7 7 10)
theorem t185578_ok : checkTreeNode 11 72 13 [1,4,0,2,6,12,9,11,7,3] [] [] t185578 = true := by
  decide +kernel
def t185577 : CertTree := (.conflictDup 1 4 7 9)
theorem t185577_ok : checkTreeNode 11 72 13 [1,4,12,2,6,0,9,11,7,3] [] [] t185577 = true := by
  decide +kernel
def t185576 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185576_ok : checkTreeNode 11 72 13 [1,4,0,2,6,0,9,11,7,3] [12] [] t185576 = true := by
  decide +kernel
def t185575 : CertTree := (.conflictDup 3 6 7 9)
theorem t185575_ok : checkTreeNode 11 72 13 [1,4,0,2,6,11,9,12,7,3] [] [] t185575 = true := by
  decide +kernel
def t185574 : CertTree := (.conflictDup 2 5 5 7)
theorem t185574_ok : checkTreeNode 11 72 13 [1,4,12,2,6,11,9,0,7,3] [] [] t185574 = true := by
  decide +kernel
def t185573 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185573_ok : checkTreeNode 11 72 13 [1,4,0,2,6,11,9,0,7,3] [12] [] t185573 = true := by
  decide +kernel
def t185572 : CertTree := (.conflictDup 5 7 7 10)
theorem t185572_ok : checkTreeNode 11 72 13 [1,4,0,2,6,9,12,11,7,3] [] [] t185572 = true := by
  decide +kernel
def t185571 : CertTree := (.conflictDup 1 4 7 9)
theorem t185571_ok : checkTreeNode 11 72 13 [1,4,12,2,6,9,0,11,7,3] [] [] t185571 = true := by
  decide +kernel
def t185570 : CertTree := (.dual 6 [(1,p 0x2239cc24418820c2)] [])
theorem t185570_ok : checkTreeNode 11 72 13 [1,4,0,2,6,9,0,11,7,3] [12] [] t185570 = true := by
  decide +kernel
def t185569 : CertTree := (.branch false t208554 [(2,t208555)])
theorem t185569_ok : checkTreeNode 11 72 13 [1,4,0,2,6,9,11,12,7,3] [] [] t185569 = true := by
  dsimp only [t185569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208554_ok,t208555_ok]
  decide +kernel
def t185568 : CertTree := (.conflictDup 2 5 5 7)
theorem t185568_ok : checkTreeNode 11 72 13 [1,4,12,2,6,9,11,0,7,3] [] [] t185568 = true := by
  decide +kernel
def t185567 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185567_ok : checkTreeNode 11 72 13 [1,4,0,2,6,9,11,0,7,3] [12] [] t185567 = true := by
  decide +kernel
def t185566 : CertTree := (.advance 4 6 t208553)
theorem t185566_ok : checkTreeNode 11 72 13 [1,4,0,2,6,7,11,10,9,3] [] [] t185566 = true := by
  dsimp only [t185566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208553_ok]
  decide +kernel
def t153870 : CertTree := (.conflictDup 3 6 7 10)
theorem t153870_ok : checkTreeNode 11 72 12 [1,4,0,2,11,6,8,9,7,3] [] [] t153870 = true := by
  decide +kernel
def t153869 : CertTree := (.conflictDup 0 3 7 9)
theorem t153869_ok : checkTreeNode 11 72 12 [1,4,11,2,0,6,8,9,7,3] [] [] t153869 = true := by
  decide +kernel
def t153868 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t153868_ok : checkTreeNode 11 72 12 [1,4,0,2,0,6,8,9,7,3] [11] [] t153868 = true := by
  decide +kernel
def t153867 : CertTree := (.branch false t185590 [(2,t185591),(7,t185592)])
theorem t153867_ok : checkTreeNode 11 72 12 [1,4,0,2,9,6,8,0,7,3] [] [] t153867 = true := by
  dsimp only [t153867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185590_ok,t185591_ok,t185592_ok]
  decide +kernel
def t153866 : CertTree := (.conflictDup 3 7 7 10)
theorem t153866_ok : checkTreeNode 11 72 12 [1,4,0,2,8,6,7,11,9,3] [] [] t153866 = true := by
  decide +kernel
def t153865 : CertTree := (.conflictDup 2 4 5 7)
theorem t153865_ok : checkTreeNode 11 72 12 [1,4,11,2,8,6,7,0,9,3] [] [] t153865 = true := by
  decide +kernel
def t153864 : CertTree := (.dual 10 [(1,p 0x2a4a0e34518828c2),(5,p 0x4210)] [])
theorem t153864_ok : checkTreeNode 11 72 12 [1,4,0,2,8,6,7,0,9,3] [11] [] t153864 = true := by
  decide +kernel
def t153863 : CertTree := (.branch false t185587 [(2,t185588),(6,t185589)])
theorem t153863_ok : checkTreeNode 11 72 12 [1,4,0,2,7,6,0,10,8,3] [] [] t153863 = true := by
  dsimp only [t153863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185587_ok,t185588_ok,t185589_ok]
  decide +kernel
def t153862 : CertTree := (.branch false t185584 [(2,t185585),(7,t185586)])
theorem t153862_ok : checkTreeNode 11 72 12 [1,4,0,2,7,6,10,0,8,3] [] [] t153862 = true := by
  dsimp only [t153862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185584_ok,t185585_ok,t185586_ok]
  decide +kernel
def t153861 : CertTree := (.branch false t185582 [(2,t185583)])
theorem t153861_ok : checkTreeNode 11 72 12 [1,4,0,2,7,6,10,8,11,3] [] [] t153861 = true := by
  dsimp only [t153861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185582_ok,t185583_ok]
  decide +kernel
def t153860 : CertTree := (.conflictDup 0 4 6 8)
theorem t153860_ok : checkTreeNode 11 72 12 [1,4,11,2,7,6,10,8,0,3] [] [] t153860 = true := by
  decide +kernel
def t153859 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153859_ok : checkTreeNode 11 72 12 [1,4,0,2,7,6,10,8,0,3] [11] [] t153859 = true := by
  decide +kernel
def t153858 : CertTree := (.conflictDup 5 7 8 10)
theorem t153858_ok : checkTreeNode 11 72 12 [1,4,0,2,7,6,8,10,11,3] [] [] t153858 = true := by
  decide +kernel
def t153857 : CertTree := (.conflictDup 0 4 6 8)
theorem t153857_ok : checkTreeNode 11 72 12 [1,4,11,2,7,6,8,10,0,3] [] [] t153857 = true := by
  decide +kernel
def t153856 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153856_ok : checkTreeNode 11 72 12 [1,4,0,2,7,6,8,10,0,3] [11] [] t153856 = true := by
  decide +kernel
def t153855 : CertTree := (.branch false t185579 [(2,t185580),(5,t185581)])
theorem t153855_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,11,9,7,3] [] [] t153855 = true := by
  dsimp only [t153855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185579_ok,t185580_ok,t185581_ok]
  decide +kernel
def t153854 : CertTree := (.conflictDup 3 6 7 10)
theorem t153854_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,0,9,7,3] [] [] t153854 = true := by
  decide +kernel
def t153853 : CertTree := (.conflictDup 2 5 7 10)
theorem t153853_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,0,9,7,3] [] [] t153853 = true := by
  decide +kernel
def t153852 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t153852_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,0,9,7,3] [11] [] t153852 = true := by
  decide +kernel
def t153851 : CertTree := (.branch false t185576 [(2,t185577),(5,t185578)])
theorem t153851_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,9,11,7,3] [] [] t153851 = true := by
  dsimp only [t153851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185576_ok,t185577_ok,t185578_ok]
  decide +kernel
def t153850 : CertTree := (.branch false t185573 [(2,t185574),(7,t185575)])
theorem t153850_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,9,0,7,3] [] [] t153850 = true := by
  dsimp only [t153850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185573_ok,t185574_ok,t185575_ok]
  decide +kernel
def t153849 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t153849_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,9,0,7,3] [] [] t153849 = true := by
  decide +kernel
def t153848 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t153848_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,9,0,7,3] [11] [] t153848 = true := by
  decide +kernel
def t153847 : CertTree := (.branch false t185570 [(2,t185571),(6,t185572)])
theorem t153847_ok : checkTreeNode 11 72 12 [1,4,0,2,6,9,0,11,7,3] [] [] t153847 = true := by
  dsimp only [t153847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185570_ok,t185571_ok,t185572_ok]
  decide +kernel
def t153846 : CertTree := (.branch false t185567 [(2,t185568),(7,t185569)])
theorem t153846_ok : checkTreeNode 11 72 12 [1,4,0,2,6,9,11,0,7,3] [] [] t153846 = true := by
  dsimp only [t153846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185567_ok,t185568_ok,t185569_ok]
  decide +kernel
def t153845 : CertTree := (.conflictDup 1 3 4 6)
theorem t153845_ok : checkTreeNode 11 72 12 [1,4,11,2,6,9,0,0,7,3] [] [] t153845 = true := by
  decide +kernel
def t153844 : CertTree := (.dual 7 [(1,p 0xa9e39cc2c418820c2)] [])
theorem t153844_ok : checkTreeNode 11 72 12 [1,4,0,2,6,9,0,0,7,3] [11] [] t153844 = true := by
  decide +kernel
def t153843 : CertTree := (.conflictDup 3 6 7 10)
theorem t153843_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,10,7,9,3] [] [] t153843 = true := by
  decide +kernel
def t153842 : CertTree := (.conflictDup 2 5 7 10)
theorem t153842_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,10,7,9,3] [] [] t153842 = true := by
  decide +kernel
def t153841 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t153841_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,10,7,9,3] [11] [] t153841 = true := by
  decide +kernel
def t153840 : CertTree := (.conflictDup 5 7 7 10)
theorem t153840_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,9,7,10,3] [] [] t153840 = true := by
  decide +kernel
def t153839 : CertTree := (.conflictDup 2 4 8 10)
theorem t153839_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,9,7,10,3] [] [] t153839 = true := by
  decide +kernel
def t153838 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t153838_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,9,7,10,3] [11] [] t153838 = true := by
  decide +kernel
def t153837 : CertTree := (.conflictDup 3 6 7 9)
theorem t153837_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,7,10,9,3] [] [] t153837 = true := by
  decide +kernel
def t153836 : CertTree := (.conflictDup 2 5 7 9)
theorem t153836_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,7,10,9,3] [] [] t153836 = true := by
  decide +kernel
def t153835 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t153835_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,7,10,9,3] [11] [] t153835 = true := by
  decide +kernel
def t153834 : CertTree := (.conflictDup 4 7 7 10)
theorem t153834_ok : checkTreeNode 11 72 12 [1,4,0,2,6,10,7,11,9,3] [] [] t153834 = true := by
  decide +kernel
def t153833 : CertTree := (.conflictDup 1 4 5 7)
theorem t153833_ok : checkTreeNode 11 72 12 [1,4,11,2,6,10,7,0,9,3] [] [] t153833 = true := by
  decide +kernel
def t153832 : CertTree := (.dual 9 [(1,p 0x2a520e2c518828c2)] [])
theorem t153832_ok : checkTreeNode 11 72 12 [1,4,0,2,6,10,7,0,9,3] [11] [] t153832 = true := by
  decide +kernel
def t153831 : CertTree := (.conflictDup 3 6 7 9)
theorem t153831_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,7,9,10,3] [] [] t153831 = true := by
  decide +kernel
def t153830 : CertTree := (.conflictDup 2 4 8 10)
theorem t153830_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,7,9,10,3] [] [] t153830 = true := by
  decide +kernel
def t153829 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t153829_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,7,9,10,3] [11] [] t153829 = true := by
  decide +kernel
def t153828 : CertTree := (.conflictDup 3 7 7 10)
theorem t153828_ok : checkTreeNode 11 72 12 [1,4,0,2,6,9,7,11,10,3] [] [] t153828 = true := by
  decide +kernel
def t153827 : CertTree := (.conflictDup 2 4 8 10)
theorem t153827_ok : checkTreeNode 11 72 12 [1,4,11,2,6,9,7,0,10,3] [] [] t153827 = true := by
  decide +kernel
def t153826 : CertTree := (.dual 9 [(1,p 0x2a520e2c518828c2)] [])
theorem t153826_ok : checkTreeNode 11 72 12 [1,4,0,2,6,9,7,0,10,3] [11] [] t153826 = true := by
  decide +kernel
def t153825 : CertTree := (.advance 8 10 t185566)
theorem t153825_ok : checkTreeNode 11 72 12 [1,4,0,2,6,7,11,10,9,3] [] [] t153825 = true := by
  dsimp only [t153825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185566_ok]
  decide +kernel
def t153824 : CertTree := (.conflictDup 2 5 7 9)
theorem t153824_ok : checkTreeNode 11 72 12 [1,4,11,2,6,7,0,10,9,3] [] [] t153824 = true := by
  decide +kernel
def t153823 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t153823_ok : checkTreeNode 11 72 12 [1,4,0,2,6,7,0,10,9,3] [11] [] t153823 = true := by
  decide +kernel
def t153822 : CertTree := (.conflictDup 4 7 7 10)
theorem t153822_ok : checkTreeNode 11 72 12 [1,4,0,2,6,7,10,11,9,3] [] [] t153822 = true := by
  decide +kernel
def t153821 : CertTree := (.conflictDup 1 4 5 7)
theorem t153821_ok : checkTreeNode 11 72 12 [1,4,11,2,6,7,10,0,9,3] [] [] t153821 = true := by
  decide +kernel
def t153820 : CertTree := (.dual 9 [(1,p 0x2a520e2c518828c2)] [])
theorem t153820_ok : checkTreeNode 11 72 12 [1,4,0,2,6,7,10,0,9,3] [11] [] t153820 = true := by
  decide +kernel
def t153819 : CertTree := (.conflictDup 4 7 7 10)
theorem t153819_ok : checkTreeNode 11 72 12 [1,4,0,2,6,7,10,9,11,3] [] [] t153819 = true := by
  decide +kernel
def t153818 : CertTree := (.conflictDup 2 5 6 8)
theorem t153818_ok : checkTreeNode 11 72 12 [1,4,11,2,6,7,10,9,0,3] [] [] t153818 = true := by
  decide +kernel
def t153817 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153817_ok : checkTreeNode 11 72 12 [1,4,0,2,6,7,10,9,0,3] [11] [] t153817 = true := by
  decide +kernel
def t153816 : CertTree := (.conflictDup 3 7 7 10)
theorem t153816_ok : checkTreeNode 11 72 12 [1,4,0,2,6,7,9,10,11,3] [] [] t153816 = true := by
  decide +kernel
def t153815 : CertTree := (.conflictDup 2 5 6 8)
theorem t153815_ok : checkTreeNode 11 72 12 [1,4,11,2,6,7,9,10,0,3] [] [] t153815 = true := by
  decide +kernel
def t153814 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153814_ok : checkTreeNode 11 72 12 [1,4,0,2,6,7,9,10,0,3] [11] [] t153814 = true := by
  decide +kernel
def t116134 : CertTree := (.branch false t153868 [(2,t153869),(4,t153870)])
theorem t116134_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,8,9,7,3] [] [] t116134 = true := by
  dsimp only [t116134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153868_ok,t153869_ok,t153870_ok]
  decide +kernel
def t116133 : CertTree := (.advance 3 5 t153867)
theorem t116133_ok : checkTreeNode 11 72 11 [1,4,0,2,9,6,8,0,7,3] [] [] t116133 = true := by
  dsimp only [t116133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153867_ok]
  decide +kernel
def t116132 : CertTree := (.conflictDup 3 5 8 10)
theorem t116132_ok : checkTreeNode 11 72 11 [1,4,0,2,10,6,8,7,9,3] [] [] t116132 = true := by
  decide +kernel
def t116131 : CertTree := (.conflictDup 2 4 8 10)
theorem t116131_ok : checkTreeNode 11 72 11 [1,4,10,2,0,6,8,7,9,3] [] [] t116131 = true := by
  decide +kernel
def t116130 : CertTree := (.dual 10001 [(435,p 0x1e39482c418820c2),(869,p 0x1a314824418820c2),(870,p 0x34629020c6)] [])
theorem t116130_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,8,7,9,3] [10] [] t116130 = true := by
  decide +kernel
def t116129 : CertTree := (.conflictDup 4 6 6 8)
theorem t116129_ok : checkTreeNode 11 72 11 [1,4,0,2,10,6,7,9,8,3] [] [] t116129 = true := by
  decide +kernel
def t116128 : CertTree := (.conflictDup 0 4 7 9)
theorem t116128_ok : checkTreeNode 11 72 11 [1,4,10,2,0,6,7,9,8,3] [] [] t116128 = true := by
  decide +kernel
def t116127 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t116127_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,7,9,8,3] [10] [] t116127 = true := by
  decide +kernel
def t116126 : CertTree := (.conflictDup 3 5 8 10)
theorem t116126_ok : checkTreeNode 11 72 11 [1,4,0,2,10,6,7,8,9,3] [] [] t116126 = true := by
  decide +kernel
def t116125 : CertTree := (.conflictDup 2 4 8 10)
theorem t116125_ok : checkTreeNode 11 72 11 [1,4,10,2,0,6,7,8,9,3] [] [] t116125 = true := by
  decide +kernel
def t116124 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t116124_ok : checkTreeNode 11 72 11 [1,4,0,2,0,6,7,8,9,3] [10] [] t116124 = true := by
  decide +kernel
def t116123 : CertTree := (.branch false t153864 [(2,t153865),(7,t153866)])
theorem t116123_ok : checkTreeNode 11 72 11 [1,4,0,2,8,6,7,0,9,3] [] [] t116123 = true := by
  dsimp only [t116123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153864_ok,t153865_ok,t153866_ok]
  decide +kernel
def t116122 : CertTree := (.advance 8 10 t153863)
theorem t116122_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,0,10,8,3] [] [] t116122 = true := by
  dsimp only [t116122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153863_ok]
  decide +kernel
def t116121 : CertTree := (.advance 8 10 t153862)
theorem t116121_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,10,0,8,3] [] [] t116121 = true := by
  dsimp only [t116121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153862_ok]
  decide +kernel
def t116120 : CertTree := (.conflictDup 0 3 3 6)
theorem t116120_ok : checkTreeNode 11 72 11 [1,4,10,2,7,6,0,0,8,3] [] [] t116120 = true := by
  decide +kernel
def t116119 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t116119_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,0,0,8,3] [10] [] t116119 = true := by
  decide +kernel
def t116118 : CertTree := (.conflictDup 4 6 8 10)
theorem t116118_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,0,8,10,3] [] [] t116118 = true := by
  decide +kernel
def t116117 : CertTree := (.branch false t153859 [(2,t153860),(8,t153861)])
theorem t116117_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,10,8,0,3] [] [] t116117 = true := by
  dsimp only [t116117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153859_ok,t153860_ok,t153861_ok]
  decide +kernel
def t116116 : CertTree := (.conflictDup 0 3 3 6)
theorem t116116_ok : checkTreeNode 11 72 11 [1,4,10,2,7,6,0,8,0,3] [] [] t116116 = true := by
  decide +kernel
def t116115 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116115_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,0,8,0,3] [10] [] t116115 = true := by
  decide +kernel
def t116114 : CertTree := (.conflictDup 4 6 8 10)
theorem t116114_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,8,0,10,3] [] [] t116114 = true := by
  decide +kernel
def t116113 : CertTree := (.branch false t153856 [(2,t153857),(8,t153858)])
theorem t116113_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,8,10,0,3] [] [] t116113 = true := by
  dsimp only [t116113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153856_ok,t153857_ok,t153858_ok]
  decide +kernel
def t116112 : CertTree := (.conflictDup 1 3 5 7)
theorem t116112_ok : checkTreeNode 11 72 11 [1,4,10,2,7,6,8,0,0,3] [] [] t116112 = true := by
  decide +kernel
def t116111 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(3333,p 0x4a52)] [])
theorem t116111_ok : checkTreeNode 11 72 11 [1,4,0,2,7,6,8,0,0,3] [10] [] t116111 = true := by
  decide +kernel
def t116110 : CertTree := (.branch false t153852 [(2,t153853),(5,t153854),(6,t153855)])
theorem t116110_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,0,9,7,3] [] [] t116110 = true := by
  dsimp only [t116110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153852_ok,t153853_ok,t153854_ok,t153855_ok]
  decide +kernel
def t116109 : CertTree := (.branch false t153848 [(2,t153849),(5,t153850),(7,t153851)])
theorem t116109_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,9,0,7,3] [] [] t116109 = true := by
  dsimp only [t116109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153848_ok,t153849_ok,t153850_ok,t153851_ok]
  decide +kernel
def t116108 : CertTree := (.branch false t153844 [(2,t153845),(6,t153846),(7,t153847)])
theorem t116108_ok : checkTreeNode 11 72 11 [1,4,0,2,6,9,0,0,7,3] [] [] t116108 = true := by
  dsimp only [t116108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153844_ok,t153845_ok,t153846_ok,t153847_ok]
  decide +kernel
def t116107 : CertTree := (.branch false t153841 [(2,t153842),(5,t153843)])
theorem t116107_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,10,7,9,3] [] [] t116107 = true := by
  dsimp only [t116107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153841_ok,t153842_ok,t153843_ok]
  decide +kernel
def t116106 : CertTree := (.conflictDup 4 6 7 9)
theorem t116106_ok : checkTreeNode 11 72 11 [1,4,0,2,6,10,0,7,9,3] [] [] t116106 = true := by
  decide +kernel
def t116105 : CertTree := (.conflictDup 2 4 8 10)
theorem t116105_ok : checkTreeNode 11 72 11 [1,4,10,2,6,0,0,7,9,3] [] [] t116105 = true := by
  decide +kernel
def t116104 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t116104_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,0,7,9,3] [10] [] t116104 = true := by
  decide +kernel
def t116103 : CertTree := (.branch false t153838 [(2,t153839),(5,t153840)])
theorem t116103_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,9,7,10,3] [] [] t116103 = true := by
  dsimp only [t116103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153838_ok,t153839_ok,t153840_ok]
  decide +kernel
def t116102 : CertTree := (.conflictDup 4 6 6 8)
theorem t116102_ok : checkTreeNode 11 72 11 [1,4,0,2,6,10,9,7,0,3] [] [] t116102 = true := by
  decide +kernel
def t116101 : CertTree := (.conflictDup 1 4 6 8)
theorem t116101_ok : checkTreeNode 11 72 11 [1,4,10,2,6,0,9,7,0,3] [] [] t116101 = true := by
  decide +kernel
def t116100 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116100_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,9,7,0,3] [10] [] t116100 = true := by
  decide +kernel
def t116099 : CertTree := (.conflictDup 3 6 7 9)
theorem t116099_ok : checkTreeNode 11 72 11 [1,4,0,2,6,9,0,7,10,3] [] [] t116099 = true := by
  decide +kernel
def t116098 : CertTree := (.conflictDup 3 6 6 8)
theorem t116098_ok : checkTreeNode 11 72 11 [1,4,0,2,6,9,10,7,0,3] [] [] t116098 = true := by
  decide +kernel
def t116097 : CertTree := (.conflictDup 0 3 4 6)
theorem t116097_ok : checkTreeNode 11 72 11 [1,4,10,2,6,9,0,7,0,3] [] [] t116097 = true := by
  decide +kernel
def t116096 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116096_ok : checkTreeNode 11 72 11 [1,4,0,2,6,9,0,7,0,3] [10] [] t116096 = true := by
  decide +kernel
def t116095 : CertTree := (.branch false t153835 [(2,t153836),(5,t153837)])
theorem t116095_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,7,10,9,3] [] [] t116095 = true := by
  dsimp only [t116095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153835_ok,t153836_ok,t153837_ok]
  decide +kernel
def t116094 : CertTree := (.branch false t153832 [(2,t153833),(7,t153834)])
theorem t116094_ok : checkTreeNode 11 72 11 [1,4,0,2,6,10,7,0,9,3] [] [] t116094 = true := by
  dsimp only [t116094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153832_ok,t153833_ok,t153834_ok]
  decide +kernel
def t116093 : CertTree := (.conflictDup 2 4 8 10)
theorem t116093_ok : checkTreeNode 11 72 11 [1,4,10,2,6,0,7,0,9,3] [] [] t116093 = true := by
  decide +kernel
def t116092 : CertTree := (.dual 9999 [(139,p 0x2a520e54a31451883c618828c2),(833,p 0x2a520e448314398834518828c2)] [])
theorem t116092_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,7,0,9,3] [10] [] t116092 = true := by
  decide +kernel
def t116091 : CertTree := (.branch false t153829 [(2,t153830),(5,t153831)])
theorem t116091_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,7,9,10,3] [] [] t116091 = true := by
  dsimp only [t116091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153829_ok,t153830_ok,t153831_ok]
  decide +kernel
def t116090 : CertTree := (.conflictDup 4 6 6 8)
theorem t116090_ok : checkTreeNode 11 72 11 [1,4,0,2,6,10,7,9,0,3] [] [] t116090 = true := by
  decide +kernel
def t116089 : CertTree := (.conflictDup 1 4 6 8)
theorem t116089_ok : checkTreeNode 11 72 11 [1,4,10,2,6,0,7,9,0,3] [] [] t116089 = true := by
  decide +kernel
def t116088 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116088_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,7,9,0,3] [10] [] t116088 = true := by
  decide +kernel
def t116087 : CertTree := (.branch false t153826 [(2,t153827),(7,t153828)])
theorem t116087_ok : checkTreeNode 11 72 11 [1,4,0,2,6,9,7,0,10,3] [] [] t116087 = true := by
  dsimp only [t116087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153826_ok,t153827_ok,t153828_ok]
  decide +kernel
def t116086 : CertTree := (.conflictDup 3 6 6 8)
theorem t116086_ok : checkTreeNode 11 72 11 [1,4,0,2,6,9,7,10,0,3] [] [] t116086 = true := by
  decide +kernel
def t116085 : CertTree := (.conflictDup 1 4 5 7)
theorem t116085_ok : checkTreeNode 11 72 11 [1,4,10,2,6,9,7,0,0,3] [] [] t116085 = true := by
  decide +kernel
def t116084 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(3333,p 0x4a52)] [])
theorem t116084_ok : checkTreeNode 11 72 11 [1,4,0,2,6,9,7,0,0,3] [10] [] t116084 = true := by
  decide +kernel
def t116083 : CertTree := (.branch false t153823 [(2,t153824),(6,t153825)])
theorem t116083_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,0,10,9,3] [] [] t116083 = true := by
  dsimp only [t116083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153823_ok,t153824_ok,t153825_ok]
  decide +kernel
def t116082 : CertTree := (.branch false t153820 [(2,t153821),(7,t153822)])
theorem t116082_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,10,0,9,3] [] [] t116082 = true := by
  dsimp only [t116082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153820_ok,t153821_ok,t153822_ok]
  decide +kernel
def t116081 : CertTree := (.conflictDup 2 4 8 10)
theorem t116081_ok : checkTreeNode 11 72 11 [1,4,10,2,6,7,0,0,9,3] [] [] t116081 = true := by
  decide +kernel
def t116080 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t116080_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,0,0,9,3] [10] [] t116080 = true := by
  decide +kernel
def t116079 : CertTree := (.conflictDup 4 6 8 10)
theorem t116079_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,0,9,10,3] [] [] t116079 = true := by
  decide +kernel
def t116078 : CertTree := (.branch false t153817 [(2,t153818),(8,t153819)])
theorem t116078_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,10,9,0,3] [] [] t116078 = true := by
  dsimp only [t116078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153817_ok,t153818_ok,t153819_ok]
  decide +kernel
def t116077 : CertTree := (.conflictDup 0 3 3 6)
theorem t116077_ok : checkTreeNode 11 72 11 [1,4,10,2,6,7,0,9,0,3] [] [] t116077 = true := by
  decide +kernel
def t116076 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116076_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,0,9,0,3] [10] [] t116076 = true := by
  decide +kernel
def t116075 : CertTree := (.conflictDup 4 6 8 10)
theorem t116075_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,9,0,10,3] [] [] t116075 = true := by
  decide +kernel
def t116074 : CertTree := (.branch false t153814 [(2,t153815),(8,t153816)])
theorem t116074_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,9,10,0,3] [] [] t116074 = true := by
  dsimp only [t116074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153814_ok,t153815_ok,t153816_ok]
  decide +kernel
def t116073 : CertTree := (.conflictDup 1 4 5 7)
theorem t116073_ok : checkTreeNode 11 72 11 [1,4,10,2,6,7,9,0,0,3] [] [] t116073 = true := by
  decide +kernel
def t116072 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(3333,p 0x4a52)] [])
theorem t116072_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,9,0,0,3] [10] [] t116072 = true := by
  decide +kernel
def t77633 : CertTree := (.conflictDup 5 7 7 9)
theorem t77633_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,9,8,7,3] [] [] t77633 = true := by
  decide +kernel
def t77632 : CertTree := (.conflictDup 4 6 7 9)
theorem t77632_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,0,8,7,3] [] [] t77632 = true := by
  decide +kernel
def t77631 : CertTree := (.conflictDup 1 4 7 9)
theorem t77631_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,0,8,7,3] [] [] t77631 = true := by
  decide +kernel
def t77630 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t77630_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,0,8,7,3] [9] [] t77630 = true := by
  decide +kernel
def t77629 : CertTree := (.advance 8 10 t116134)
theorem t77629_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,8,9,7,3] [] [] t77629 = true := by
  dsimp only [t77629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116134_ok]
  decide +kernel
def t77628 : CertTree := (.advance 8 10 t116133)
theorem t77628_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,8,0,7,3] [] [] t77628 = true := by
  dsimp only [t77628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116133_ok]
  decide +kernel
def t77627 : CertTree := (.conflictDup 0 3 5 7)
theorem t77627_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,8,0,7,3] [] [] t77627 = true := by
  decide +kernel
def t77626 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t77626_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,8,0,7,3] [9] [] t77626 = true := by
  decide +kernel
def t77625 : CertTree := (.conflictDup 5 7 7 9)
theorem t77625_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,9,7,8,3] [] [] t77625 = true := by
  decide +kernel
def t77624 : CertTree := (.conflictDup 3 5 8 10)
theorem t77624_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,0,7,8,3] [] [] t77624 = true := by
  decide +kernel
def t77623 : CertTree := (.conflictDup 2 4 8 10)
theorem t77623_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,0,7,8,3] [] [] t77623 = true := by
  decide +kernel
def t77622 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t77622_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,0,7,8,3] [9] [] t77622 = true := by
  decide +kernel
def t77621 : CertTree := (.branch false t116130 [(2,t116131),(4,t116132)])
theorem t77621_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,8,7,9,3] [] [] t77621 = true := by
  dsimp only [t77621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116130_ok,t116131_ok,t116132_ok]
  decide +kernel
def t77620 : CertTree := (.conflictDup 4 6 6 8)
theorem t77620_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,8,7,0,3] [] [] t77620 = true := by
  decide +kernel
def t77619 : CertTree := (.conflictDup 1 4 6 8)
theorem t77619_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,8,7,0,3] [] [] t77619 = true := by
  decide +kernel
def t77618 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t77618_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,8,7,0,3] [9] [] t77618 = true := by
  decide +kernel
def t77617 : CertTree := (.conflictDup 3 6 7 9)
theorem t77617_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,0,7,9,3] [] [] t77617 = true := by
  decide +kernel
def t77616 : CertTree := (.conflictDup 3 6 6 8)
theorem t77616_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,9,7,0,3] [] [] t77616 = true := by
  decide +kernel
def t77615 : CertTree := (.conflictDup 0 3 4 6)
theorem t77615_ok : checkTreeNode 11 72 10 [1,4,9,2,8,6,0,7,0,3] [] [] t77615 = true := by
  decide +kernel
def t77614 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t77614_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,0,7,0,3] [9] [] t77614 = true := by
  decide +kernel
def t77613 : CertTree := (.branch false t116127 [(2,t116128),(4,t116129)])
theorem t77613_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,7,9,8,3] [] [] t77613 = true := by
  dsimp only [t77613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116127_ok,t116128_ok,t116129_ok]
  decide +kernel
def t77612 : CertTree := (.conflictDup 3 5 8 10)
theorem t77612_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,7,0,8,3] [] [] t77612 = true := by
  decide +kernel
def t77611 : CertTree := (.conflictDup 2 4 8 10)
theorem t77611_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,7,0,8,3] [] [] t77611 = true := by
  decide +kernel
def t77610 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t77610_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,7,0,8,3] [9] [] t77610 = true := by
  decide +kernel
def t77609 : CertTree := (.branch false t116124 [(2,t116125),(4,t116126)])
theorem t77609_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,7,8,9,3] [] [] t77609 = true := by
  dsimp only [t77609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116124_ok,t116125_ok,t116126_ok]
  decide +kernel
def t77608 : CertTree := (.conflictDup 4 6 6 8)
theorem t77608_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,7,8,0,3] [] [] t77608 = true := by
  decide +kernel
def t77607 : CertTree := (.conflictDup 1 4 6 8)
theorem t77607_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,7,8,0,3] [] [] t77607 = true := by
  decide +kernel
def t77606 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t77606_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,7,8,0,3] [9] [] t77606 = true := by
  decide +kernel
def t77605 : CertTree := (.advance 3 5 t116123)
theorem t77605_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,7,0,9,3] [] [] t77605 = true := by
  dsimp only [t77605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116123_ok]
  decide +kernel
def t77604 : CertTree := (.conflictDup 3 6 6 8)
theorem t77604_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,7,9,0,3] [] [] t77604 = true := by
  decide +kernel
def t77603 : CertTree := (.conflictDup 1 3 5 7)
theorem t77603_ok : checkTreeNode 11 72 10 [1,4,9,2,8,6,7,0,0,3] [] [] t77603 = true := by
  decide +kernel
def t77602 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t77602_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,7,0,0,3] [9] [] t77602 = true := by
  decide +kernel
def t77601 : CertTree := (.branch false t116119 [(2,t116120),(6,t116121),(7,t116122)])
theorem t77601_ok : checkTreeNode 11 72 10 [1,4,0,2,7,6,0,0,8,3] [] [] t77601 = true := by
  dsimp only [t77601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116119_ok,t116120_ok,t116121_ok,t116122_ok]
  decide +kernel
def t77600 : CertTree := (.branch false t116115 [(2,t116116),(6,t116117),(8,t116118)])
theorem t77600_ok : checkTreeNode 11 72 10 [1,4,0,2,7,6,0,8,0,3] [] [] t77600 = true := by
  dsimp only [t77600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116115_ok,t116116_ok,t116117_ok,t116118_ok]
  decide +kernel
def t77599 : CertTree := (.branch false t116111 [(2,t116112),(7,t116113),(8,t116114)])
theorem t77599_ok : checkTreeNode 11 72 10 [1,4,0,2,7,6,8,0,0,3] [] [] t77599 = true := by
  dsimp only [t77599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116111_ok,t116112_ok,t116113_ok,t116114_ok]
  decide +kernel
def t77598 : CertTree := (.advance 8 10 t116110)
theorem t77598_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,9,7,3] [] [] t77598 = true := by
  dsimp only [t77598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116110_ok]
  decide +kernel
def t77597 : CertTree := (.advance 8 10 t116109)
theorem t77597_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,9,0,7,3] [] [] t77597 = true := by
  dsimp only [t77597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116109_ok]
  decide +kernel
def t77596 : CertTree := (.advance 8 10 t116108)
theorem t77596_ok : checkTreeNode 11 72 10 [1,4,0,2,6,9,0,0,7,3] [] [] t77596 = true := by
  dsimp only [t77596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116108_ok]
  decide +kernel
def t77595 : CertTree := (.dual 10000 [(1111,p 0x5533c63143188),(2222,p 0x99e318c),(3334,p 0x1e318c)] [])
theorem t77595_ok : checkTreeNode 11 72 10 [1,4,9,2,6,0,0,0,7,3] [] [] t77595 = true := by
  decide +kernel
def t77594 : CertTree := (.dual 10000 [(1111,p 0x5533c631431882c418820c2),(2222,p 0x133c631818c6),(3334,p 0x1e318c)] [])
theorem t77594_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,0,7,3] [9] [] t77594 = true := by
  decide +kernel
def t77593 : CertTree := (.branch false t116104 [(2,t116105),(5,t116106),(6,t116107)])
theorem t77593_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,7,9,3] [] [] t77593 = true := by
  dsimp only [t77593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116104_ok,t116105_ok,t116106_ok,t116107_ok]
  decide +kernel
def t77592 : CertTree := (.branch false t116100 [(2,t116101),(5,t116102),(8,t116103)])
theorem t77592_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,9,7,0,3] [] [] t77592 = true := by
  dsimp only [t77592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116100_ok,t116101_ok,t116102_ok,t116103_ok]
  decide +kernel
def t77591 : CertTree := (.branch false t116096 [(2,t116097),(6,t116098),(8,t116099)])
theorem t77591_ok : checkTreeNode 11 72 10 [1,4,0,2,6,9,0,7,0,3] [] [] t77591 = true := by
  dsimp only [t77591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116096_ok,t116097_ok,t116098_ok,t116099_ok]
  decide +kernel
def t77590 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t77590_ok : checkTreeNode 11 72 10 [1,4,9,2,6,0,0,7,0,3] [] [] t77590 = true := by
  decide +kernel
def t77589 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t77589_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,7,0,3] [9] [] t77589 = true := by
  decide +kernel
def t77588 : CertTree := (.branch false t116092 [(2,t116093),(5,t116094),(7,t116095)])
theorem t77588_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,7,0,9,3] [] [] t77588 = true := by
  dsimp only [t77588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116092_ok,t116093_ok,t116094_ok,t116095_ok]
  decide +kernel
def t77587 : CertTree := (.branch false t116088 [(2,t116089),(5,t116090),(8,t116091)])
theorem t77587_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,7,9,0,3] [] [] t77587 = true := by
  dsimp only [t77587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116088_ok,t116089_ok,t116090_ok,t116091_ok]
  decide +kernel
def t77586 : CertTree := (.branch false t116084 [(2,t116085),(7,t116086),(8,t116087)])
theorem t77586_ok : checkTreeNode 11 72 10 [1,4,0,2,6,9,7,0,0,3] [] [] t77586 = true := by
  dsimp only [t77586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116084_ok,t116085_ok,t116086_ok,t116087_ok]
  decide +kernel
def t77585 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t77585_ok : checkTreeNode 11 72 10 [1,4,9,2,6,0,7,0,0,3] [] [] t77585 = true := by
  decide +kernel
def t77584 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t77584_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,7,0,0,3] [9] [] t77584 = true := by
  decide +kernel
def t77583 : CertTree := (.branch false t116080 [(2,t116081),(6,t116082),(7,t116083)])
theorem t77583_ok : checkTreeNode 11 72 10 [1,4,0,2,6,7,0,0,9,3] [] [] t77583 = true := by
  dsimp only [t77583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116080_ok,t116081_ok,t116082_ok,t116083_ok]
  decide +kernel
def t77582 : CertTree := (.branch false t116076 [(2,t116077),(6,t116078),(8,t116079)])
theorem t77582_ok : checkTreeNode 11 72 10 [1,4,0,2,6,7,0,9,0,3] [] [] t77582 = true := by
  dsimp only [t77582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116076_ok,t116077_ok,t116078_ok,t116079_ok]
  decide +kernel
def t77581 : CertTree := (.branch false t116072 [(2,t116073),(7,t116074),(8,t116075)])
theorem t77581_ok : checkTreeNode 11 72 10 [1,4,0,2,6,7,9,0,0,3] [] [] t77581 = true := by
  dsimp only [t77581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116072_ok,t116073_ok,t116074_ok,t116075_ok]
  decide +kernel
def t77580 : CertTree := (.conflictDup 1 3 4 6)
theorem t77580_ok : checkTreeNode 11 72 10 [1,4,9,2,6,7,0,0,0,3] [] [] t77580 = true := by
  decide +kernel
def t77579 : CertTree := (.dual 10004 [(667,p 0xaaaa90730839441c834618830c2),(2000,p 0x1544739c18c6),(1333,p 0x9a239ce),(667,p 0x264210)] [])
theorem t77579_ok : checkTreeNode 11 72 10 [1,4,0,2,6,7,0,0,0,3] [9] [] t77579 = true := by
  decide +kernel
def t44435 : CertTree := (.branch false t77630 [(2,t77631),(4,t77632),(6,t77633)])
theorem t44435_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,8,7,3] [] [] t44435 = true := by
  dsimp only [t44435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77630_ok,t77631_ok,t77632_ok,t77633_ok]
  decide +kernel
def t44434 : CertTree := (.branch false t77626 [(2,t77627),(4,t77628),(7,t77629)])
theorem t44434_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,8,0,7,3] [] [] t44434 = true := by
  dsimp only [t44434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77626_ok,t77627_ok,t77628_ok,t77629_ok]
  decide +kernel
def t44433 : CertTree := (.conflictDup 3 5 8 10)
theorem t44433_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,0,0,7,3] [] [] t44433 = true := by
  decide +kernel
def t44432 : CertTree := (.conflictDup 2 4 8 10)
theorem t44432_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,0,0,7,3] [] [] t44432 = true := by
  decide +kernel
def t44431 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t44431_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,0,7,3] [8] [] t44431 = true := by
  decide +kernel
def t44430 : CertTree := (.branch false t77622 [(2,t77623),(4,t77624),(6,t77625)])
theorem t44430_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,7,8,3] [] [] t44430 = true := by
  dsimp only [t44430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77622_ok,t77623_ok,t77624_ok,t77625_ok]
  decide +kernel
def t44429 : CertTree := (.branch false t77618 [(2,t77619),(4,t77620),(8,t77621)])
theorem t44429_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,8,7,0,3] [] [] t44429 = true := by
  dsimp only [t44429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77618_ok,t77619_ok,t77620_ok,t77621_ok]
  decide +kernel
def t44428 : CertTree := (.branch false t77614 [(2,t77615),(6,t77616),(8,t77617)])
theorem t44428_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,0,7,0,3] [] [] t44428 = true := by
  dsimp only [t44428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77614_ok,t77615_ok,t77616_ok,t77617_ok]
  decide +kernel
def t44427 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44427_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,0,7,0,3] [] [] t44427 = true := by
  decide +kernel
def t44426 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t44426_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,7,0,3] [8] [] t44426 = true := by
  decide +kernel
def t44425 : CertTree := (.branch false t77610 [(2,t77611),(4,t77612),(7,t77613)])
theorem t44425_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,7,0,8,3] [] [] t44425 = true := by
  dsimp only [t44425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77610_ok,t77611_ok,t77612_ok,t77613_ok]
  decide +kernel
def t44424 : CertTree := (.branch false t77606 [(2,t77607),(4,t77608),(8,t77609)])
theorem t44424_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,7,8,0,3] [] [] t44424 = true := by
  dsimp only [t44424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77606_ok,t77607_ok,t77608_ok,t77609_ok]
  decide +kernel
def t44423 : CertTree := (.branch false t77602 [(2,t77603),(7,t77604),(8,t77605)])
theorem t44423_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,7,0,0,3] [] [] t44423 = true := by
  dsimp only [t44423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77602_ok,t77603_ok,t77604_ok,t77605_ok]
  decide +kernel
def t44422 : CertTree := (.conflictDup 0 3 5 7)
theorem t44422_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,7,0,0,3] [] [] t44422 = true := by
  decide +kernel
def t44421 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t44421_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,7,0,0,3] [8] [] t44421 = true := by
  decide +kernel
def t44420 : CertTree := (.advance 3 5 t77601)
theorem t44420_ok : checkTreeNode 11 72 9 [1,4,0,2,7,6,0,0,8,3] [] [] t44420 = true := by
  dsimp only [t44420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77601_ok]
  decide +kernel
def t44419 : CertTree := (.advance 3 5 t77600)
theorem t44419_ok : checkTreeNode 11 72 9 [1,4,0,2,7,6,0,8,0,3] [] [] t44419 = true := by
  dsimp only [t44419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77600_ok]
  decide +kernel
def t44418 : CertTree := (.advance 3 5 t77599)
theorem t44418_ok : checkTreeNode 11 72 9 [1,4,0,2,7,6,8,0,0,3] [] [] t44418 = true := by
  dsimp only [t44418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77599_ok]
  decide +kernel
def t44417 : CertTree := (.conflictDup 0 3 4 6)
theorem t44417_ok : checkTreeNode 11 72 9 [1,4,8,2,7,6,0,0,0,3] [] [] t44417 = true := by
  decide +kernel
def t44416 : CertTree := (.dual 9997 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x264210)] [])
theorem t44416_ok : checkTreeNode 11 72 9 [1,4,0,2,7,6,0,0,0,3] [8] [] t44416 = true := by
  decide +kernel
def t44415 : CertTree := (.branch false t77594 [(2,t77595),(5,t77596),(6,t77597),(7,t77598)])
theorem t44415_ok : checkTreeNode 11 72 9 [1,4,0,2,6,0,0,0,7,3] [] [] t44415 = true := by
  dsimp only [t44415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77594_ok,t77595_ok,t77596_ok,t77597_ok,t77598_ok]
  decide +kernel
def t44414 : CertTree := (.branch false t77589 [(2,t77590),(5,t77591),(6,t77592),(8,t77593)])
theorem t44414_ok : checkTreeNode 11 72 9 [1,4,0,2,6,0,0,7,0,3] [] [] t44414 = true := by
  dsimp only [t44414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77589_ok,t77590_ok,t77591_ok,t77592_ok,t77593_ok]
  decide +kernel
def t44413 : CertTree := (.branch false t77584 [(2,t77585),(5,t77586),(7,t77587),(8,t77588)])
theorem t44413_ok : checkTreeNode 11 72 9 [1,4,0,2,6,0,7,0,0,3] [] [] t44413 = true := by
  dsimp only [t44413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77584_ok,t77585_ok,t77586_ok,t77587_ok,t77588_ok]
  decide +kernel
def t44412 : CertTree := (.branch false t77579 [(2,t77580),(6,t77581),(7,t77582),(8,t77583)])
theorem t44412_ok : checkTreeNode 11 72 9 [1,4,0,2,6,7,0,0,0,3] [] [] t44412 = true := by
  dsimp only [t44412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77579_ok,t77580_ok,t77581_ok,t77582_ok,t77583_ok]
  decide +kernel
def t21772 : CertTree := (.branch false t44431 [(2,t44432),(4,t44433),(6,t44434),(7,t44435)])
theorem t21772_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,0,7,3] [] [] t21772 = true := by
  dsimp only [t21772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44431_ok,t44432_ok,t44433_ok,t44434_ok,t44435_ok]
  decide +kernel
def t21771 : CertTree := (.branch false t44426 [(2,t44427),(4,t44428),(6,t44429),(8,t44430)])
theorem t21771_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,7,0,3] [] [] t21771 = true := by
  dsimp only [t21771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44426_ok,t44427_ok,t44428_ok,t44429_ok,t44430_ok]
  decide +kernel
def t21770 : CertTree := (.branch false t44421 [(2,t44422),(4,t44423),(7,t44424),(8,t44425)])
theorem t21770_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,7,0,0,3] [] [] t21770 = true := by
  dsimp only [t21770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44421_ok,t44422_ok,t44423_ok,t44424_ok,t44425_ok]
  decide +kernel
def t21769 : CertTree := (.branch false t44416 [(2,t44417),(6,t44418),(7,t44419),(8,t44420)])
theorem t21769_ok : checkTreeNode 11 72 8 [1,4,0,2,7,6,0,0,0,3] [] [] t21769 = true := by
  dsimp only [t21769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44416_ok,t44417_ok,t44418_ok,t44419_ok,t44420_ok]
  decide +kernel
def t21768 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t21768_ok : checkTreeNode 11 72 8 [1,4,7,2,0,6,0,0,0,3] [] [] t21768 = true := by
  decide +kernel
def t21767 : CertTree := (.dual 10000 [(526,p 0x1555528e622394834518828c2),(527,p 0x1555520e61e31482c418820c2),(175,p 0x155511ce61a314824418820c2),(351,p 0x4c8420294a)] [])
theorem t21767_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,0,0,3] [7] [] t21767 = true := by
  decide +kernel
def t21766 : CertTree := (.advance 3 5 t44415)
theorem t21766_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,0,7,3] [] [] t21766 = true := by
  dsimp only [t21766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44415_ok]
  decide +kernel
def t21765 : CertTree := (.advance 3 5 t44414)
theorem t21765_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,7,0,3] [] [] t21765 = true := by
  dsimp only [t21765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44414_ok]
  decide +kernel
def t21764 : CertTree := (.advance 3 5 t44413)
theorem t21764_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,7,0,0,3] [] [] t21764 = true := by
  dsimp only [t21764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44413_ok]
  decide +kernel
def t21763 : CertTree := (.advance 3 5 t44412)
theorem t21763_ok : checkTreeNode 11 72 8 [1,4,0,2,6,7,0,0,0,3] [] [] t21763 = true := by
  dsimp only [t21763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44412_ok]
  decide +kernel
def t21762 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t21762_ok : checkTreeNode 11 72 8 [1,4,7,2,6,0,0,0,0,3] [] [] t21762 = true := by
  decide +kernel
def t21761 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t21761_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,0,0,3] [7] [] t21761 = true := by
  decide +kernel
def t8234 : CertTree := (.branch false t21767 [(2,t21768),(4,t21769),(6,t21770),(7,t21771),(8,t21772)])
theorem t8234_ok : checkTreeNode 11 72 7 [1,4,0,2,0,6,0,0,0,3] [] [] t8234 = true := by
  dsimp only [t8234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21767_ok,t21768_ok,t21769_ok,t21770_ok,t21771_ok,t21772_ok]
  decide +kernel
def t8233 : CertTree := (.branch false t21761 [(2,t21762),(5,t21763),(6,t21764),(7,t21765),(8,t21766)])
theorem t8233_ok : checkTreeNode 11 72 7 [1,4,0,2,6,0,0,0,0,3] [] [] t8233 = true := by
  dsimp only [t8233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21761_ok,t21762_ok,t21763_ok,t21764_ok,t21765_ok,t21766_ok]
  decide +kernel
def t8232 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t8232_ok : checkTreeNode 11 72 7 [1,4,6,2,0,0,0,0,0,3] [] [] t8232 = true := by
  decide +kernel
def t8231 : CertTree := (.dual 10003 [(1429,p 0x2aaaa89e31482c418820c2),(1428,p 0x25291a294a)] [])
theorem t8231_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,0,0,3] [6] [] t8231 = true := by
  decide +kernel
end Pure11L72
