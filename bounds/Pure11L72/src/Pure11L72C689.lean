import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226415 : CertTree := (.conflictDup 1 4 5 9)
theorem t226415_ok : checkTreeNode 11 72 16 [1,3,15,8,10,6,11,2,7,5] [] [] t226415 = true := by
  decide +kernel
def t226414 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226414_ok : checkTreeNode 11 72 16 [1,3,0,8,10,6,11,2,7,5] [15] [] t226414 = true := by
  decide +kernel
def t226413 : CertTree := (.conflictDup 0 3 6 9)
theorem t226413_ok : checkTreeNode 11 72 16 [1,3,15,7,6,12,8,2,9,5] [] [] t226413 = true := by
  decide +kernel
def t226412 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226412_ok : checkTreeNode 11 72 16 [1,3,0,7,6,12,8,2,9,5] [15] [] t226412 = true := by
  decide +kernel
def t226411 : CertTree := (.conflictDup 0 4 6 10)
theorem t226411_ok : checkTreeNode 11 72 16 [1,3,15,6,10,8,11,2,7,5] [] [] t226411 = true := by
  decide +kernel
def t226410 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226410_ok : checkTreeNode 11 72 16 [1,3,0,6,10,8,11,2,7,5] [15] [] t226410 = true := by
  decide +kernel
def t221597 : CertTree := (.branch false t226414 [(2,t226415)])
theorem t221597_ok : checkTreeNode 11 72 15 [1,3,0,8,10,6,11,2,7,5] [] [] t221597 = true := by
  dsimp only [t221597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226414_ok,t226415_ok]
  decide +kernel
def t221596 : CertTree := (.conflictDup 3 5 7 10)
theorem t221596_ok : checkTreeNode 11 72 15 [1,3,8,14,6,10,7,2,13,5] [] [] t221596 = true := by
  decide +kernel
def t221595 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221595_ok : checkTreeNode 11 72 15 [1,3,8,0,6,10,7,2,13,5] [14] [] t221595 = true := by
  decide +kernel
def t221594 : CertTree := (.branch false t226412 [(2,t226413)])
theorem t221594_ok : checkTreeNode 11 72 15 [1,3,0,7,6,12,8,2,9,5] [] [] t221594 = true := by
  dsimp only [t221594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226412_ok,t226413_ok]
  decide +kernel
def t221593 : CertTree := (.branch false t226410 [(2,t226411)])
theorem t221593_ok : checkTreeNode 11 72 15 [1,3,0,6,10,8,11,2,7,5] [] [] t221593 = true := by
  dsimp only [t221593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226410_ok,t226411_ok]
  decide +kernel
def t210553 : CertTree := (.advance 7 10 t221597)
theorem t210553_ok : checkTreeNode 11 72 14 [1,3,0,8,10,6,11,2,7,5] [] [] t210553 = true := by
  dsimp only [t210553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221597_ok]
  decide +kernel
def t210552 : CertTree := (.branch false t221595 [(3,t221596)])
theorem t210552_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,7,2,13,5] [] [] t210552 = true := by
  dsimp only [t210552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221595_ok,t221596_ok]
  decide +kernel
def t210551 : CertTree := (.conflictDup 3 5 5 8)
theorem t210551_ok : checkTreeNode 11 72 14 [1,3,8,13,6,10,7,2,0,5] [] [] t210551 = true := by
  decide +kernel
def t210550 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210550_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,7,2,0,5] [13] [] t210550 = true := by
  decide +kernel
def t210549 : CertTree := (.advance 8 10 t221594)
theorem t210549_ok : checkTreeNode 11 72 14 [1,3,0,7,6,12,8,2,9,5] [] [] t210549 = true := by
  dsimp only [t210549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221594_ok]
  decide +kernel
def t210548 : CertTree := (.advance 7 10 t221593)
theorem t210548_ok : checkTreeNode 11 72 14 [1,3,0,6,10,8,11,2,7,5] [] [] t210548 = true := by
  dsimp only [t210548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221593_ok]
  decide +kernel
def t189080 : CertTree := (.advance 6 8 t210553)
theorem t189080_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,11,2,7,5] [] [] t189080 = true := by
  dsimp only [t189080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210553_ok]
  decide +kernel
def t189079 : CertTree := (.branch false t210550 [(3,t210551),(8,t210552)])
theorem t189079_ok : checkTreeNode 11 72 13 [1,3,8,0,6,10,7,2,0,5] [] [] t189079 = true := by
  dsimp only [t189079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210550_ok,t210551_ok,t210552_ok]
  decide +kernel
def t189078 : CertTree := (.advance 3 5 t210549)
theorem t189078_ok : checkTreeNode 11 72 13 [1,3,0,7,6,12,8,2,9,5] [] [] t189078 = true := by
  dsimp only [t189078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210549_ok]
  decide +kernel
def t189077 : CertTree := (.conflictDup 0 3 7 10)
theorem t189077_ok : checkTreeNode 11 72 13 [1,3,12,7,6,0,8,2,9,5] [] [] t189077 = true := by
  decide +kernel
def t189076 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189076_ok : checkTreeNode 11 72 13 [1,3,0,7,6,0,8,2,9,5] [12] [] t189076 = true := by
  decide +kernel
def t189075 : CertTree := (.advance 6 8 t210548)
theorem t189075_ok : checkTreeNode 11 72 13 [1,3,0,6,10,8,11,2,7,5] [] [] t189075 = true := by
  dsimp only [t189075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210548_ok]
  decide +kernel
def t189074 : CertTree := (.conflictDup 3 5 5 7)
theorem t189074_ok : checkTreeNode 11 72 13 [1,3,0,6,12,11,7,2,8,5] [] [] t189074 = true := by
  decide +kernel
def t189073 : CertTree := (.conflictDup 1 3 7 10)
theorem t189073_ok : checkTreeNode 11 72 13 [1,3,12,6,0,11,7,2,8,5] [] [] t189073 = true := by
  decide +kernel
def t189072 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189072_ok : checkTreeNode 11 72 13 [1,3,0,6,0,11,7,2,8,5] [12] [] t189072 = true := by
  decide +kernel
def t189071 : CertTree := (.conflictDup 4 6 6 9)
theorem t189071_ok : checkTreeNode 11 72 13 [1,3,0,6,12,7,9,2,8,5] [] [] t189071 = true := by
  decide +kernel
def t189070 : CertTree := (.conflictDup 1 3 7 10)
theorem t189070_ok : checkTreeNode 11 72 13 [1,3,12,6,0,7,9,2,8,5] [] [] t189070 = true := by
  decide +kernel
def t189069 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189069_ok : checkTreeNode 11 72 13 [1,3,0,6,0,7,9,2,8,5] [12] [] t189069 = true := by
  decide +kernel
def t189068 : CertTree := (.conflictDup 4 6 6 9)
theorem t189068_ok : checkTreeNode 11 72 13 [1,3,0,6,12,7,8,2,9,5] [] [] t189068 = true := by
  decide +kernel
def t189067 : CertTree := (.conflictDup 0 3 7 10)
theorem t189067_ok : checkTreeNode 11 72 13 [1,3,12,6,0,7,8,2,9,5] [] [] t189067 = true := by
  decide +kernel
def t189066 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189066_ok : checkTreeNode 11 72 13 [1,3,0,6,0,7,8,2,9,5] [12] [] t189066 = true := by
  decide +kernel
def t189065 : CertTree := (.conflictDup 4 6 6 9)
theorem t189065_ok : checkTreeNode 11 72 13 [1,3,0,6,7,12,8,2,9,5] [] [] t189065 = true := by
  decide +kernel
def t189064 : CertTree := (.conflictDup 0 3 7 10)
theorem t189064_ok : checkTreeNode 11 72 13 [1,3,12,6,7,0,8,2,9,5] [] [] t189064 = true := by
  decide +kernel
def t189063 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189063_ok : checkTreeNode 11 72 13 [1,3,0,6,7,0,8,2,9,5] [12] [] t189063 = true := by
  decide +kernel
def t158846 : CertTree := (.advance 8 10 t189080)
theorem t158846_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,11,2,7,5] [] [] t158846 = true := by
  dsimp only [t158846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189080_ok]
  decide +kernel
def t158845 : CertTree := (.conflictDup 1 3 7 10)
theorem t158845_ok : checkTreeNode 11 72 12 [1,3,11,8,10,6,0,2,7,5] [] [] t158845 = true := by
  decide +kernel
def t158844 : CertTree := (.dual 8 [(1,p 0x2641cc24318818c2),(1,p 0x2239cc24318818c2)] [])
theorem t158844_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,0,2,7,5] [11] [] t158844 = true := by
  decide +kernel
def t158843 : CertTree := (.conflictDup 3 5 7 10)
theorem t158843_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,7,2,11,5] [] [] t158843 = true := by
  decide +kernel
def t158842 : CertTree := (.conflictDup 0 3 5 8)
theorem t158842_ok : checkTreeNode 11 72 12 [1,3,11,10,8,6,7,2,0,5] [] [] t158842 = true := by
  decide +kernel
def t158841 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158841_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,7,2,0,5] [11] [] t158841 = true := by
  decide +kernel
def t158840 : CertTree := (.conflictDup 4 6 8 10)
theorem t158840_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,7,2,11,5] [] [] t158840 = true := by
  decide +kernel
def t158839 : CertTree := (.conflictDup 0 3 5 8)
theorem t158839_ok : checkTreeNode 11 72 12 [1,3,11,8,10,6,7,2,0,5] [] [] t158839 = true := by
  decide +kernel
def t158838 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158838_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,7,2,0,5] [11] [] t158838 = true := by
  decide +kernel
def t158837 : CertTree := (.conflictDup 4 6 6 9)
theorem t158837_ok : checkTreeNode 11 72 12 [1,3,0,0,6,11,8,2,7,5] [] [] t158837 = true := by
  decide +kernel
def t158836 : CertTree := (.conflictDup 3 5 6 9)
theorem t158836_ok : checkTreeNode 11 72 12 [1,3,0,11,6,0,8,2,7,5] [] [] t158836 = true := by
  decide +kernel
def t158835 : CertTree := (.conflictDup 1 3 7 10)
theorem t158835_ok : checkTreeNode 11 72 12 [1,3,11,0,6,0,8,2,7,5] [] [] t158835 = true := by
  decide +kernel
def t158834 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t158834_ok : checkTreeNode 11 72 12 [1,3,0,0,6,0,8,2,7,5] [11] [] t158834 = true := by
  decide +kernel
def t158833 : CertTree := (.conflictDup 4 6 6 9)
theorem t158833_ok : checkTreeNode 11 72 12 [1,3,0,0,6,11,7,2,8,5] [] [] t158833 = true := by
  decide +kernel
def t158832 : CertTree := (.conflictDup 3 5 6 9)
theorem t158832_ok : checkTreeNode 11 72 12 [1,3,0,11,6,0,7,2,8,5] [] [] t158832 = true := by
  decide +kernel
def t158831 : CertTree := (.conflictDup 0 3 7 10)
theorem t158831_ok : checkTreeNode 11 72 12 [1,3,11,0,6,0,7,2,8,5] [] [] t158831 = true := by
  decide +kernel
def t158830 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t158830_ok : checkTreeNode 11 72 12 [1,3,0,0,6,0,7,2,8,5] [11] [] t158830 = true := by
  decide +kernel
def t158829 : CertTree := (.conflictDup 3 5 8 10)
theorem t158829_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,7,2,11,5] [] [] t158829 = true := by
  decide +kernel
def t158828 : CertTree := (.conflictDup 0 3 5 7)
theorem t158828_ok : checkTreeNode 11 72 12 [1,3,11,10,6,8,7,2,0,5] [] [] t158828 = true := by
  decide +kernel
def t158827 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158827_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,7,2,0,5] [11] [] t158827 = true := by
  decide +kernel
def t158826 : CertTree := (.conflictDup 4 6 7 10)
theorem t158826_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,7,2,10,5] [] [] t158826 = true := by
  decide +kernel
def t158825 : CertTree := (.conflictDup 0 3 8 10)
theorem t158825_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,7,2,10,5] [] [] t158825 = true := by
  decide +kernel
def t158824 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158824_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,7,2,10,5] [11] [] t158824 = true := by
  decide +kernel
def t158823 : CertTree := (.conflictDup 4 6 8 10)
theorem t158823_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,7,2,11,5] [] [] t158823 = true := by
  decide +kernel
def t158822 : CertTree := (.conflictDup 2 4 5 8)
theorem t158822_ok : checkTreeNode 11 72 12 [1,3,11,8,6,10,7,2,0,5] [] [] t158822 = true := by
  decide +kernel
def t158821 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158821_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,7,2,0,5] [11] [] t158821 = true := by
  decide +kernel
def t158820 : CertTree := (.advance 0 3 t189079)
theorem t158820_ok : checkTreeNode 11 72 12 [1,3,8,0,6,10,7,2,0,5] [] [] t158820 = true := by
  dsimp only [t158820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189079_ok]
  decide +kernel
def t158819 : CertTree := (.branch false t189076 [(2,t189077),(5,t189078)])
theorem t158819_ok : checkTreeNode 11 72 12 [1,3,0,7,6,0,8,2,9,5] [] [] t158819 = true := by
  dsimp only [t158819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189076_ok,t189077_ok,t189078_ok]
  decide +kernel
def t158818 : CertTree := (.conflictDup 3 5 7 9)
theorem t158818_ok : checkTreeNode 11 72 12 [1,3,0,7,6,9,8,2,11,5] [] [] t158818 = true := by
  decide +kernel
def t158817 : CertTree := (.conflictDup 0 3 4 6)
theorem t158817_ok : checkTreeNode 11 72 12 [1,3,11,7,6,9,8,2,0,5] [] [] t158817 = true := by
  decide +kernel
def t158816 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158816_ok : checkTreeNode 11 72 12 [1,3,0,7,6,9,8,2,0,5] [11] [] t158816 = true := by
  decide +kernel
def t158815 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t158815_ok : checkTreeNode 11 72 12 [1,3,0,6,0,11,8,2,7,5] [] [] t158815 = true := by
  decide +kernel
def t158814 : CertTree := (.conflictDup 3 5 6 9)
theorem t158814_ok : checkTreeNode 11 72 12 [1,3,0,6,11,0,8,2,7,5] [] [] t158814 = true := by
  decide +kernel
def t158813 : CertTree := (.conflictDup 1 3 7 10)
theorem t158813_ok : checkTreeNode 11 72 12 [1,3,11,6,0,0,8,2,7,5] [] [] t158813 = true := by
  decide +kernel
def t158812 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t158812_ok : checkTreeNode 11 72 12 [1,3,0,6,0,0,8,2,7,5] [11] [] t158812 = true := by
  decide +kernel
def t158811 : CertTree := (.advance 8 10 t189075)
theorem t158811_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,11,2,7,5] [] [] t158811 = true := by
  dsimp only [t158811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189075_ok]
  decide +kernel
def t158810 : CertTree := (.conflictDup 1 3 7 10)
theorem t158810_ok : checkTreeNode 11 72 12 [1,3,11,6,10,8,0,2,7,5] [] [] t158810 = true := by
  decide +kernel
def t158809 : CertTree := (.dual 8 [(1,p 0x2641cc24318818c2),(1,p 0x2239cc24318818c2)] [])
theorem t158809_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,0,2,7,5] [11] [] t158809 = true := by
  decide +kernel
def t158808 : CertTree := (.branch false t189072 [(2,t189073),(4,t189074)])
theorem t158808_ok : checkTreeNode 11 72 12 [1,3,0,6,0,11,7,2,8,5] [] [] t158808 = true := by
  dsimp only [t158808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189072_ok,t189073_ok,t189074_ok]
  decide +kernel
def t158807 : CertTree := (.conflictDup 3 5 6 9)
theorem t158807_ok : checkTreeNode 11 72 12 [1,3,0,6,11,0,7,2,8,5] [] [] t158807 = true := by
  decide +kernel
def t158806 : CertTree := (.conflictDup 0 3 7 10)
theorem t158806_ok : checkTreeNode 11 72 12 [1,3,11,6,0,0,7,2,8,5] [] [] t158806 = true := by
  decide +kernel
def t158805 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t158805_ok : checkTreeNode 11 72 12 [1,3,0,6,0,0,7,2,8,5] [11] [] t158805 = true := by
  decide +kernel
def t158804 : CertTree := (.conflictDup 3 5 8 10)
theorem t158804_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,7,2,11,5] [] [] t158804 = true := by
  decide +kernel
def t158803 : CertTree := (.conflictDup 2 4 5 8)
theorem t158803_ok : checkTreeNode 11 72 12 [1,3,11,6,10,8,7,2,0,5] [] [] t158803 = true := by
  decide +kernel
def t158802 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158802_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,7,2,0,5] [11] [] t158802 = true := by
  decide +kernel
def t158801 : CertTree := (.conflictDup 2 4 8 10)
theorem t158801_ok : checkTreeNode 11 72 12 [1,3,10,6,0,8,7,2,11,5] [] [] t158801 = true := by
  decide +kernel
def t158800 : CertTree := (.conflictDup 3 5 5 8)
theorem t158800_ok : checkTreeNode 11 72 12 [1,3,10,6,11,8,7,2,0,5] [] [] t158800 = true := by
  decide +kernel
def t158799 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t158799_ok : checkTreeNode 11 72 12 [1,3,10,6,0,8,7,2,0,5] [11] [] t158799 = true := by
  decide +kernel
def t158798 : CertTree := (.conflictDup 4 6 6 9)
theorem t158798_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,7,2,10,5] [] [] t158798 = true := by
  decide +kernel
def t158797 : CertTree := (.conflictDup 0 3 8 10)
theorem t158797_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,7,2,10,5] [] [] t158797 = true := by
  decide +kernel
def t158796 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158796_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,7,2,10,5] [11] [] t158796 = true := by
  decide +kernel
def t158795 : CertTree := (.conflictDup 4 6 7 10)
theorem t158795_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,7,2,11,5] [] [] t158795 = true := by
  decide +kernel
def t158794 : CertTree := (.conflictDup 2 4 5 7)
theorem t158794_ok : checkTreeNode 11 72 12 [1,3,11,6,8,10,7,2,0,5] [] [] t158794 = true := by
  decide +kernel
def t158793 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158793_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,7,2,0,5] [11] [] t158793 = true := by
  decide +kernel
def t158792 : CertTree := (.branch false t189069 [(2,t189070),(4,t189071)])
theorem t158792_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,9,2,8,5] [] [] t158792 = true := by
  dsimp only [t158792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189069_ok,t189070_ok,t189071_ok]
  decide +kernel
def t158791 : CertTree := (.branch false t189066 [(2,t189067),(4,t189068)])
theorem t158791_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,8,2,9,5] [] [] t158791 = true := by
  dsimp only [t158791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189066_ok,t189067_ok,t189068_ok]
  decide +kernel
def t158790 : CertTree := (.branch false t189063 [(2,t189064),(5,t189065)])
theorem t158790_ok : checkTreeNode 11 72 12 [1,3,0,6,7,0,8,2,9,5] [] [] t158790 = true := by
  dsimp only [t158790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189063_ok,t189064_ok,t189065_ok]
  decide +kernel
def t158789 : CertTree := (.conflictDup 4 6 8 10)
theorem t158789_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,8,2,11,5] [] [] t158789 = true := by
  decide +kernel
def t158788 : CertTree := (.conflictDup 2 4 5 7)
theorem t158788_ok : checkTreeNode 11 72 12 [1,3,11,6,7,9,8,2,0,5] [] [] t158788 = true := by
  decide +kernel
def t158787 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158787_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,8,2,0,5] [11] [] t158787 = true := by
  decide +kernel
def t122086 : CertTree := (.conflictDup 6 8 8 10)
theorem t122086_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,10,2,7,5] [] [] t122086 = true := by
  decide +kernel
def t122085 : CertTree := (.branch false t158844 [(2,t158845),(6,t158846)])
theorem t122085_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,0,2,7,5] [] [] t122085 = true := by
  dsimp only [t122085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158844_ok,t158845_ok,t158846_ok]
  decide +kernel
def t122084 : CertTree := (.conflictDup 0 3 7 10)
theorem t122084_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,0,2,7,5] [] [] t122084 = true := by
  decide +kernel
def t122083 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t122083_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,0,2,7,5] [10] [] t122083 = true := by
  decide +kernel
def t122082 : CertTree := (.conflictDup 5 8 8 10)
theorem t122082_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,7,2,10,5] [] [] t122082 = true := by
  decide +kernel
def t122081 : CertTree := (.branch false t158841 [(2,t158842),(8,t158843)])
theorem t122081_ok : checkTreeNode 11 72 11 [1,3,0,10,8,6,7,2,0,5] [] [] t122081 = true := by
  dsimp only [t122081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158841_ok,t158842_ok,t158843_ok]
  decide +kernel
def t122080 : CertTree := (.conflictDup 1 3 5 7)
theorem t122080_ok : checkTreeNode 11 72 11 [1,3,10,0,8,6,7,2,0,5] [] [] t122080 = true := by
  decide +kernel
def t122079 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122079_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,7,2,0,5] [10] [] t122079 = true := by
  decide +kernel
def t122078 : CertTree := (.conflictDup 5 8 8 10)
theorem t122078_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,7,2,10,5] [] [] t122078 = true := by
  decide +kernel
def t122077 : CertTree := (.branch false t158838 [(2,t158839),(8,t158840)])
theorem t122077_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,7,2,0,5] [] [] t122077 = true := by
  dsimp only [t122077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158838_ok,t158839_ok,t158840_ok]
  decide +kernel
def t122076 : CertTree := (.conflictDup 1 3 5 7)
theorem t122076_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,7,2,0,5] [] [] t122076 = true := by
  decide +kernel
def t122075 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122075_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,7,2,0,5] [10] [] t122075 = true := by
  decide +kernel
def t122074 : CertTree := (.conflictDup 5 7 7 10)
theorem t122074_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,10,2,9,5] [] [] t122074 = true := by
  decide +kernel
def t122073 : CertTree := (.conflictDup 0 3 8 10)
theorem t122073_ok : checkTreeNode 11 72 11 [1,3,10,8,7,6,0,2,9,5] [] [] t122073 = true := by
  decide +kernel
def t122072 : CertTree := (.dual 10000 [(455,p 0x2a49cc24418820c2),(227,p 0x2641cc24418820c2),(454,p 0x2641cc24418818c2),(1591,p 0x20e70e18c4),(228,p 0x1ce70e18c4)] [])
theorem t122072_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,0,2,9,5] [10] [] t122072 = true := by
  decide +kernel
def t122071 : CertTree := (.conflictDup 2 4 7 10)
theorem t122071_ok : checkTreeNode 11 72 11 [1,3,8,9,7,6,0,2,10,5] [] [] t122071 = true := by
  decide +kernel
def t122070 : CertTree := (.conflictDup 0 3 6 8)
theorem t122070_ok : checkTreeNode 11 72 11 [1,3,8,9,7,6,10,2,0,5] [] [] t122070 = true := by
  decide +kernel
def t122069 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122069_ok : checkTreeNode 11 72 11 [1,3,8,9,7,6,0,2,0,5] [10] [] t122069 = true := by
  decide +kernel
def t122068 : CertTree := (.branch false t158834 [(2,t158835),(3,t158836),(5,t158837)])
theorem t122068_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,8,2,7,5] [] [] t122068 = true := by
  dsimp only [t122068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158834_ok,t158835_ok,t158836_ok,t158837_ok]
  decide +kernel
def t122067 : CertTree := (.branch false t158830 [(2,t158831),(3,t158832),(5,t158833)])
theorem t122067_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,7,2,8,5] [] [] t122067 = true := by
  dsimp only [t122067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158830_ok,t158831_ok,t158832_ok,t158833_ok]
  decide +kernel
def t122066 : CertTree := (.conflictDup 5 7 8 10)
theorem t122066_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,7,2,10,5] [] [] t122066 = true := by
  decide +kernel
def t122065 : CertTree := (.branch false t158827 [(2,t158828),(8,t158829)])
theorem t122065_ok : checkTreeNode 11 72 11 [1,3,0,10,6,8,7,2,0,5] [] [] t122065 = true := by
  dsimp only [t122065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158827_ok,t158828_ok,t158829_ok]
  decide +kernel
def t122064 : CertTree := (.conflictDup 0 3 4 6)
theorem t122064_ok : checkTreeNode 11 72 11 [1,3,10,0,6,8,7,2,0,5] [] [] t122064 = true := by
  decide +kernel
def t122063 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122063_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,7,2,0,5] [10] [] t122063 = true := by
  decide +kernel
def t122062 : CertTree := (.branch false t158824 [(2,t158825),(5,t158826)])
theorem t122062_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,7,2,10,5] [] [] t122062 = true := by
  dsimp only [t122062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158824_ok,t158825_ok,t158826_ok]
  decide +kernel
def t122061 : CertTree := (.branch false t158821 [(2,t158822),(8,t158823)])
theorem t122061_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,7,2,0,5] [] [] t122061 = true := by
  dsimp only [t122061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158821_ok,t158822_ok,t158823_ok]
  decide +kernel
def t122060 : CertTree := (.conflictDup 0 3 3 5)
theorem t122060_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,7,2,0,5] [] [] t122060 = true := by
  decide +kernel
def t122059 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122059_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,7,2,0,5] [10] [] t122059 = true := by
  decide +kernel
def t122058 : CertTree := (.conflictDup 0 3 7 9)
theorem t122058_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,7,2,10,5] [] [] t122058 = true := by
  decide +kernel
def t122057 : CertTree := (.advance 1 3 t158820)
theorem t122057_ok : checkTreeNode 11 72 11 [1,3,8,0,6,10,7,2,0,5] [] [] t122057 = true := by
  dsimp only [t122057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158820_ok]
  decide +kernel
def t122056 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122056_ok : checkTreeNode 11 72 11 [1,3,8,10,6,0,7,2,0,5] [] [] t122056 = true := by
  decide +kernel
def t122055 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122055_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,7,2,0,5] [10] [] t122055 = true := by
  decide +kernel
def t122054 : CertTree := (.conflictDup 3 6 6 9)
theorem t122054_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,9,2,10,5] [] [] t122054 = true := by
  decide +kernel
def t122053 : CertTree := (.conflictDup 2 4 5 8)
theorem t122053_ok : checkTreeNode 11 72 11 [1,3,10,8,6,7,9,2,0,5] [] [] t122053 = true := by
  decide +kernel
def t122052 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122052_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,9,2,0,5] [10] [] t122052 = true := by
  decide +kernel
def t122051 : CertTree := (.advance 7 9 t158819)
theorem t122051_ok : checkTreeNode 11 72 11 [1,3,0,7,6,0,8,2,9,5] [] [] t122051 = true := by
  dsimp only [t122051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158819_ok]
  decide +kernel
def t122050 : CertTree := (.branch false t158816 [(2,t158817),(8,t158818)])
theorem t122050_ok : checkTreeNode 11 72 11 [1,3,0,7,6,9,8,2,0,5] [] [] t122050 = true := by
  dsimp only [t122050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158816_ok,t158817_ok,t158818_ok]
  decide +kernel
def t122049 : CertTree := (.conflictDup 5 7 7 10)
theorem t122049_ok : checkTreeNode 11 72 11 [1,3,0,7,6,8,9,2,10,5] [] [] t122049 = true := by
  decide +kernel
def t122048 : CertTree := (.conflictDup 2 4 5 7)
theorem t122048_ok : checkTreeNode 11 72 11 [1,3,10,7,6,8,9,2,0,5] [] [] t122048 = true := by
  decide +kernel
def t122047 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122047_ok : checkTreeNode 11 72 11 [1,3,0,7,6,8,9,2,0,5] [10] [] t122047 = true := by
  decide +kernel
def t122046 : CertTree := (.branch false t158812 [(2,t158813),(4,t158814),(5,t158815)])
theorem t122046_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,8,2,7,5] [] [] t122046 = true := by
  dsimp only [t122046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158812_ok,t158813_ok,t158814_ok,t158815_ok]
  decide +kernel
def t122045 : CertTree := (.conflictDup 6 8 8 10)
theorem t122045_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,10,2,7,5] [] [] t122045 = true := by
  decide +kernel
def t122044 : CertTree := (.branch false t158809 [(2,t158810),(6,t158811)])
theorem t122044_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,0,2,7,5] [] [] t122044 = true := by
  dsimp only [t122044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158809_ok,t158810_ok,t158811_ok]
  decide +kernel
def t122043 : CertTree := (.conflictDup 0 3 7 10)
theorem t122043_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,0,2,7,5] [] [] t122043 = true := by
  decide +kernel
def t122042 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t122042_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,0,2,7,5] [10] [] t122042 = true := by
  decide +kernel
def t122041 : CertTree := (.branch false t158805 [(2,t158806),(4,t158807),(5,t158808)])
theorem t122041_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,7,2,8,5] [] [] t122041 = true := by
  dsimp only [t122041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158805_ok,t158806_ok,t158807_ok,t158808_ok]
  decide +kernel
def t122040 : CertTree := (.conflictDup 5 7 8 10)
theorem t122040_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,7,2,10,5] [] [] t122040 = true := by
  decide +kernel
def t122039 : CertTree := (.branch false t158802 [(2,t158803),(8,t158804)])
theorem t122039_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,7,2,0,5] [] [] t122039 = true := by
  dsimp only [t122039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158802_ok,t158803_ok,t158804_ok]
  decide +kernel
def t122038 : CertTree := (.branch false t158799 [(4,t158800),(8,t158801)])
theorem t122038_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,7,2,0,5] [] [] t122038 = true := by
  dsimp only [t122038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158799_ok,t158800_ok,t158801_ok]
  decide +kernel
def t122037 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122037_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,7,2,0,5] [10] [] t122037 = true := by
  decide +kernel
def t122036 : CertTree := (.branch false t158796 [(2,t158797),(5,t158798)])
theorem t122036_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,7,2,10,5] [] [] t122036 = true := by
  dsimp only [t122036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158796_ok,t158797_ok,t158798_ok]
  decide +kernel
def t122035 : CertTree := (.branch false t158793 [(2,t158794),(8,t158795)])
theorem t122035_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,7,2,0,5] [] [] t122035 = true := by
  dsimp only [t122035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158793_ok,t158794_ok,t158795_ok]
  decide +kernel
def t122034 : CertTree := (.conflictDup 0 3 3 5)
theorem t122034_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,7,2,0,5] [] [] t122034 = true := by
  decide +kernel
def t122033 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122033_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,7,2,0,5] [10] [] t122033 = true := by
  decide +kernel
def t122032 : CertTree := (.advance 6 8 t158792)
theorem t122032_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,9,2,8,5] [] [] t122032 = true := by
  dsimp only [t122032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158792_ok]
  decide +kernel
def t122031 : CertTree := (.advance 7 9 t158791)
theorem t122031_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,8,2,9,5] [] [] t122031 = true := by
  dsimp only [t122031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158791_ok]
  decide +kernel
def t122030 : CertTree := (.conflictDup 4 6 8 10)
theorem t122030_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,9,2,10,5] [] [] t122030 = true := by
  decide +kernel
def t122029 : CertTree := (.conflictDup 2 4 5 7)
theorem t122029_ok : checkTreeNode 11 72 11 [1,3,10,6,8,7,9,2,0,5] [] [] t122029 = true := by
  decide +kernel
def t122028 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122028_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,9,2,0,5] [10] [] t122028 = true := by
  decide +kernel
def t122027 : CertTree := (.advance 7 9 t158790)
theorem t122027_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,8,2,9,5] [] [] t122027 = true := by
  dsimp only [t122027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158790_ok]
  decide +kernel
def t122026 : CertTree := (.branch false t158787 [(2,t158788),(8,t158789)])
theorem t122026_ok : checkTreeNode 11 72 11 [1,3,0,6,7,9,8,2,0,5] [] [] t122026 = true := by
  dsimp only [t122026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158787_ok,t158788_ok,t158789_ok]
  decide +kernel
def t122025 : CertTree := (.conflictDup 3 6 6 9)
theorem t122025_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,10,2,9,5] [] [] t122025 = true := by
  decide +kernel
def t122024 : CertTree := (.conflictDup 0 3 8 10)
theorem t122024_ok : checkTreeNode 11 72 11 [1,3,10,6,7,8,0,2,9,5] [] [] t122024 = true := by
  decide +kernel
def t122023 : CertTree := (.dual 10002 [(1667,p 0x2641cc24418820c2),(1666,p 0x39ce)] [])
theorem t122023_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,0,2,9,5] [10] [] t122023 = true := by
  decide +kernel
def t122022 : CertTree := (.conflictDup 4 6 8 10)
theorem t122022_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,9,2,10,5] [] [] t122022 = true := by
  decide +kernel
def t122021 : CertTree := (.conflictDup 1 4 5 8)
theorem t122021_ok : checkTreeNode 11 72 11 [1,3,10,6,7,8,9,2,0,5] [] [] t122021 = true := by
  decide +kernel
def t122020 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122020_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,9,2,0,5] [10] [] t122020 = true := by
  decide +kernel
def t83437 : CertTree := (.branch false t122083 [(2,t122084),(4,t122085),(6,t122086)])
theorem t83437_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,2,7,5] [] [] t83437 = true := by
  dsimp only [t83437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122083_ok,t122084_ok,t122085_ok,t122086_ok]
  decide +kernel
def t83436 : CertTree := (.branch false t122079 [(2,t122080),(3,t122081),(8,t122082)])
theorem t83436_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,7,2,0,5] [] [] t83436 = true := by
  dsimp only [t83436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122079_ok,t122080_ok,t122081_ok,t122082_ok]
  decide +kernel
def t83435 : CertTree := (.branch false t122075 [(2,t122076),(4,t122077),(8,t122078)])
theorem t83435_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,7,2,0,5] [] [] t83435 = true := by
  dsimp only [t83435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122075_ok,t122076_ok,t122077_ok,t122078_ok]
  decide +kernel
def t83434 : CertTree := (.conflictDup 5 7 8 10)
theorem t83434_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,8,2,9,5] [] [] t83434 = true := by
  decide +kernel
def t83433 : CertTree := (.conflictDup 3 5 5 8)
theorem t83433_ok : checkTreeNode 11 72 10 [1,3,0,9,7,6,8,2,0,5] [] [] t83433 = true := by
  decide +kernel
def t83432 : CertTree := (.conflictDup 0 3 4 6)
theorem t83432_ok : checkTreeNode 11 72 10 [1,3,9,0,7,6,8,2,0,5] [] [] t83432 = true := by
  decide +kernel
def t83431 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t83431_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,8,2,0,5] [9] [] t83431 = true := by
  decide +kernel
def t83430 : CertTree := (.branch false t122072 [(2,t122073),(6,t122074)])
theorem t83430_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,0,2,9,5] [] [] t83430 = true := by
  dsimp only [t83430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122072_ok,t122073_ok,t122074_ok]
  decide +kernel
def t83429 : CertTree := (.conflictDup 3 5 5 7)
theorem t83429_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,9,2,0,5] [] [] t83429 = true := by
  decide +kernel
def t83428 : CertTree := (.conflictDup 0 3 4 6)
theorem t83428_ok : checkTreeNode 11 72 10 [1,3,9,8,7,6,0,2,0,5] [] [] t83428 = true := by
  decide +kernel
def t83427 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83427_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,0,2,0,5] [9] [] t83427 = true := by
  decide +kernel
def t83426 : CertTree := (.conflictDup 1 3 7 9)
theorem t83426_ok : checkTreeNode 11 72 10 [1,3,8,0,7,6,0,2,9,5] [] [] t83426 = true := by
  decide +kernel
def t83425 : CertTree := (.conflictDup 1 3 6 8)
theorem t83425_ok : checkTreeNode 11 72 10 [1,3,8,0,7,6,9,2,0,5] [] [] t83425 = true := by
  decide +kernel
def t83424 : CertTree := (.branch false t122069 [(6,t122070),(8,t122071)])
theorem t83424_ok : checkTreeNode 11 72 10 [1,3,8,9,7,6,0,2,0,5] [] [] t83424 = true := by
  dsimp only [t83424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122069_ok,t122070_ok,t122071_ok]
  decide +kernel
def t83423 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83423_ok : checkTreeNode 11 72 10 [1,3,8,0,7,6,0,2,0,5] [9] [] t83423 = true := by
  decide +kernel
def t83422 : CertTree := (.conflictDup 5 7 7 10)
theorem t83422_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,9,2,8,5] [] [] t83422 = true := by
  decide +kernel
def t83421 : CertTree := (.conflictDup 4 6 7 10)
theorem t83421_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,0,2,8,5] [] [] t83421 = true := by
  decide +kernel
def t83420 : CertTree := (.conflictDup 0 3 8 10)
theorem t83420_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,0,2,8,5] [] [] t83420 = true := by
  decide +kernel
def t83419 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83419_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,0,2,8,5] [9] [] t83419 = true := by
  decide +kernel
def t83418 : CertTree := (.conflictDup 5 7 8 10)
theorem t83418_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,8,2,9,5] [] [] t83418 = true := by
  decide +kernel
def t83417 : CertTree := (.conflictDup 3 5 5 8)
theorem t83417_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,8,2,0,5] [] [] t83417 = true := by
  decide +kernel
def t83416 : CertTree := (.conflictDup 2 4 5 8)
theorem t83416_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,8,2,0,5] [] [] t83416 = true := by
  decide +kernel
def t83415 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83415_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,8,2,0,5] [9] [] t83415 = true := by
  decide +kernel
def t83414 : CertTree := (.conflictDup 4 6 8 10)
theorem t83414_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,0,2,9,5] [] [] t83414 = true := by
  decide +kernel
def t83413 : CertTree := (.conflictDup 3 5 5 7)
theorem t83413_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,9,2,0,5] [] [] t83413 = true := by
  decide +kernel
def t83412 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83412_ok : checkTreeNode 11 72 10 [1,3,9,7,8,6,0,2,0,5] [] [] t83412 = true := by
  decide +kernel
def t83411 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83411_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,0,2,0,5] [9] [] t83411 = true := by
  decide +kernel
def t83410 : CertTree := (.conflictDup 4 6 8 10)
theorem t83410_ok : checkTreeNode 11 72 10 [1,3,7,0,8,6,0,2,9,5] [] [] t83410 = true := by
  decide +kernel
def t83409 : CertTree := (.conflictDup 0 3 6 8)
theorem t83409_ok : checkTreeNode 11 72 10 [1,3,7,0,8,6,9,2,0,5] [] [] t83409 = true := by
  decide +kernel
def t83408 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83408_ok : checkTreeNode 11 72 10 [1,3,7,9,8,6,0,2,0,5] [] [] t83408 = true := by
  decide +kernel
def t83407 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83407_ok : checkTreeNode 11 72 10 [1,3,7,0,8,6,0,2,0,5] [9] [] t83407 = true := by
  decide +kernel
def t83406 : CertTree := (.advance 6 8 t122068)
theorem t83406_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,8,2,7,5] [] [] t83406 = true := by
  dsimp only [t83406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122068_ok]
  decide +kernel
def t83405 : CertTree := (.advance 7 9 t122067)
theorem t83405_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,7,2,8,5] [] [] t83405 = true := by
  dsimp only [t83405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122067_ok]
  decide +kernel
def t83404 : CertTree := (.branch false t122063 [(2,t122064),(3,t122065),(8,t122066)])
theorem t83404_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,7,2,0,5] [] [] t83404 = true := by
  dsimp only [t83404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122063_ok,t122064_ok,t122065_ok,t122066_ok]
  decide +kernel
def t83403 : CertTree := (.branch false t122059 [(2,t122060),(5,t122061),(8,t122062)])
theorem t83403_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,7,2,0,5] [] [] t83403 = true := by
  dsimp only [t83403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122059_ok,t122060_ok,t122061_ok,t122062_ok]
  decide +kernel
def t83402 : CertTree := (.branch false t122055 [(3,t122056),(5,t122057),(8,t122058)])
theorem t83402_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,7,2,0,5] [] [] t83402 = true := by
  dsimp only [t83402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122055_ok,t122056_ok,t122057_ok,t122058_ok]
  decide +kernel
def t83401 : CertTree := (.dual 4 [(1,p 0xb24318818c2)] [])
theorem t83401_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,8,2,9,5] [] [] t83401 = true := by
  decide +kernel
def t83400 : CertTree := (.conflictDup 3 5 5 7)
theorem t83400_ok : checkTreeNode 11 72 10 [1,3,0,9,6,7,8,2,0,5] [] [] t83400 = true := by
  decide +kernel
def t83399 : CertTree := (.conflictDup 0 3 4 6)
theorem t83399_ok : checkTreeNode 11 72 10 [1,3,9,0,6,7,8,2,0,5] [] [] t83399 = true := by
  decide +kernel
def t83398 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t83398_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,8,2,0,5] [9] [] t83398 = true := by
  decide +kernel
def t83397 : CertTree := (.conflictDup 3 5 8 10)
theorem t83397_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,0,2,9,5] [] [] t83397 = true := by
  decide +kernel
def t83396 : CertTree := (.branch false t122052 [(2,t122053),(8,t122054)])
theorem t83396_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,9,2,0,5] [] [] t83396 = true := by
  dsimp only [t83396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122052_ok,t122053_ok,t122054_ok]
  decide +kernel
def t83395 : CertTree := (.conflictDup 0 3 4 6)
theorem t83395_ok : checkTreeNode 11 72 10 [1,3,9,8,6,7,0,2,0,5] [] [] t83395 = true := by
  decide +kernel
def t83394 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83394_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,0,2,0,5] [9] [] t83394 = true := by
  decide +kernel
def t83393 : CertTree := (.conflictDup 1 3 7 9)
theorem t83393_ok : checkTreeNode 11 72 10 [1,3,8,0,6,7,0,2,9,5] [] [] t83393 = true := by
  decide +kernel
def t83392 : CertTree := (.conflictDup 1 3 6 8)
theorem t83392_ok : checkTreeNode 11 72 10 [1,3,8,0,6,7,9,2,0,5] [] [] t83392 = true := by
  decide +kernel
def t83391 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83391_ok : checkTreeNode 11 72 10 [1,3,8,9,6,7,0,2,0,5] [] [] t83391 = true := by
  decide +kernel
def t83390 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83390_ok : checkTreeNode 11 72 10 [1,3,8,0,6,7,0,2,0,5] [9] [] t83390 = true := by
  decide +kernel
def t83389 : CertTree := (.advance 6 8 t122051)
theorem t83389_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,8,2,9,5] [] [] t83389 = true := by
  dsimp only [t83389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122051_ok]
  decide +kernel
def t83388 : CertTree := (.advance 6 8 t122050)
theorem t83388_ok : checkTreeNode 11 72 10 [1,3,0,7,6,9,8,2,0,5] [] [] t83388 = true := by
  dsimp only [t83388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122050_ok]
  decide +kernel
def t83387 : CertTree := (.conflictDup 0 3 3 5)
theorem t83387_ok : checkTreeNode 11 72 10 [1,3,9,7,6,0,8,2,0,5] [] [] t83387 = true := by
  decide +kernel
def t83386 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t83386_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,8,2,0,5] [9] [] t83386 = true := by
  decide +kernel
def t83385 : CertTree := (.conflictDup 4 6 8 10)
theorem t83385_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,0,2,9,5] [] [] t83385 = true := by
  decide +kernel
def t83384 : CertTree := (.branch false t122047 [(2,t122048),(8,t122049)])
theorem t83384_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,9,2,0,5] [] [] t83384 = true := by
  dsimp only [t83384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122047_ok,t122048_ok,t122049_ok]
  decide +kernel
def t83383 : CertTree := (.conflictDup 0 3 3 5)
theorem t83383_ok : checkTreeNode 11 72 10 [1,3,9,7,6,8,0,2,0,5] [] [] t83383 = true := by
  decide +kernel
def t83382 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83382_ok : checkTreeNode 11 72 10 [1,3,0,7,6,8,0,2,0,5] [9] [] t83382 = true := by
  decide +kernel
def t83381 : CertTree := (.conflictDup 4 6 8 10)
theorem t83381_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,0,2,9,5] [] [] t83381 = true := by
  decide +kernel
def t83380 : CertTree := (.conflictDup 0 3 6 8)
theorem t83380_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,9,2,0,5] [] [] t83380 = true := by
  decide +kernel
def t83379 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83379_ok : checkTreeNode 11 72 10 [1,3,7,9,6,8,0,2,0,5] [] [] t83379 = true := by
  decide +kernel
def t83378 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83378_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,0,2,0,5] [9] [] t83378 = true := by
  decide +kernel
def t83377 : CertTree := (.advance 6 8 t122046)
theorem t83377_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,8,2,7,5] [] [] t83377 = true := by
  dsimp only [t83377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122046_ok]
  decide +kernel
def t83376 : CertTree := (.branch false t122042 [(2,t122043),(4,t122044),(6,t122045)])
theorem t83376_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,2,7,5] [] [] t83376 = true := by
  dsimp only [t83376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122042_ok,t122043_ok,t122044_ok,t122045_ok]
  decide +kernel
def t83375 : CertTree := (.advance 7 9 t122041)
theorem t83375_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,7,2,8,5] [] [] t83375 = true := by
  dsimp only [t83375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122041_ok]
  decide +kernel
def t83374 : CertTree := (.branch false t122037 [(2,t122038),(4,t122039),(8,t122040)])
theorem t83374_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,7,2,0,5] [] [] t83374 = true := by
  dsimp only [t83374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122037_ok,t122038_ok,t122039_ok,t122040_ok]
  decide +kernel
def t83373 : CertTree := (.branch false t122033 [(2,t122034),(5,t122035),(8,t122036)])
theorem t83373_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,7,2,0,5] [] [] t83373 = true := by
  dsimp only [t83373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122033_ok,t122034_ok,t122035_ok,t122036_ok]
  decide +kernel
def t83372 : CertTree := (.advance 7 9 t122032)
theorem t83372_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,9,2,8,5] [] [] t83372 = true := by
  dsimp only [t83372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122032_ok]
  decide +kernel
def t83371 : CertTree := (.conflictDup 3 5 7 10)
theorem t83371_ok : checkTreeNode 11 72 10 [1,3,0,6,9,7,0,2,8,5] [] [] t83371 = true := by
  decide +kernel
def t83370 : CertTree := (.conflictDup 0 3 8 10)
theorem t83370_ok : checkTreeNode 11 72 10 [1,3,9,6,0,7,0,2,8,5] [] [] t83370 = true := by
  decide +kernel
def t83369 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83369_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,0,2,8,5] [9] [] t83369 = true := by
  decide +kernel
def t83368 : CertTree := (.advance 6 8 t122031)
theorem t83368_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,8,2,9,5] [] [] t83368 = true := by
  dsimp only [t83368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122031_ok]
  decide +kernel
def t83367 : CertTree := (.conflictDup 3 5 5 7)
theorem t83367_ok : checkTreeNode 11 72 10 [1,3,0,6,9,7,8,2,0,5] [] [] t83367 = true := by
  decide +kernel
def t83366 : CertTree := (.conflictDup 2 4 5 7)
theorem t83366_ok : checkTreeNode 11 72 10 [1,3,9,6,0,7,8,2,0,5] [] [] t83366 = true := by
  decide +kernel
def t83365 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83365_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,8,2,0,5] [9] [] t83365 = true := by
  decide +kernel
def t83364 : CertTree := (.conflictDup 3 5 8 10)
theorem t83364_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,0,2,9,5] [] [] t83364 = true := by
  decide +kernel
def t83363 : CertTree := (.branch false t122028 [(2,t122029),(8,t122030)])
theorem t83363_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,9,2,0,5] [] [] t83363 = true := by
  dsimp only [t83363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122028_ok,t122029_ok,t122030_ok]
  decide +kernel
def t83362 : CertTree := (.conflictDup 2 4 4 6)
theorem t83362_ok : checkTreeNode 11 72 10 [1,3,9,6,8,7,0,2,0,5] [] [] t83362 = true := by
  decide +kernel
def t83361 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83361_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,0,2,0,5] [9] [] t83361 = true := by
  decide +kernel
def t83360 : CertTree := (.advance 6 8 t122027)
theorem t83360_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,8,2,9,5] [] [] t83360 = true := by
  dsimp only [t83360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122027_ok]
  decide +kernel
def t83359 : CertTree := (.advance 6 8 t122026)
theorem t83359_ok : checkTreeNode 11 72 10 [1,3,0,6,7,9,8,2,0,5] [] [] t83359 = true := by
  dsimp only [t83359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122026_ok]
  decide +kernel
def t83358 : CertTree := (.conflictDup 0 3 3 5)
theorem t83358_ok : checkTreeNode 11 72 10 [1,3,9,6,7,0,8,2,0,5] [] [] t83358 = true := by
  decide +kernel
def t83357 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t83357_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,8,2,0,5] [9] [] t83357 = true := by
  decide +kernel
def t83356 : CertTree := (.branch false t122023 [(2,t122024),(6,t122025)])
theorem t83356_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,0,2,9,5] [] [] t83356 = true := by
  dsimp only [t83356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122023_ok,t122024_ok,t122025_ok]
  decide +kernel
def t83355 : CertTree := (.branch false t122020 [(2,t122021),(8,t122022)])
theorem t83355_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,9,2,0,5] [] [] t83355 = true := by
  dsimp only [t83355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122020_ok,t122021_ok,t122022_ok]
  decide +kernel
def t83354 : CertTree := (.conflictDup 2 4 4 6)
theorem t83354_ok : checkTreeNode 11 72 10 [1,3,9,6,7,8,0,2,0,5] [] [] t83354 = true := by
  decide +kernel
def t83353 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83353_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,0,2,0,5] [9] [] t83353 = true := by
  decide +kernel
def t49315 : CertTree := (.conflictDup 5 7 7 10)
theorem t49315_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,8,2,7,5] [] [] t49315 = true := by
  decide +kernel
def t49314 : CertTree := (.conflictDup 4 6 7 10)
theorem t49314_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,0,2,7,5] [] [] t49314 = true := by
  decide +kernel
def t49313 : CertTree := (.advance 7 9 t83437)
theorem t49313_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,0,2,7,5] [] [] t49313 = true := by
  dsimp only [t49313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83437_ok]
  decide +kernel
def t49312 : CertTree := (.conflictDup 0 3 8 10)
theorem t49312_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,0,2,7,5] [] [] t49312 = true := by
  decide +kernel
def t49311 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t49311_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,2,7,5] [8] [] t49311 = true := by
  decide +kernel
def t49310 : CertTree := (.conflictDup 5 7 8 10)
theorem t49310_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,7,2,8,5] [] [] t49310 = true := by
  decide +kernel
def t49309 : CertTree := (.advance 6 8 t83436)
theorem t49309_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,7,2,0,5] [] [] t49309 = true := by
  dsimp only [t49309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83436_ok]
  decide +kernel
def t49308 : CertTree := (.advance 6 8 t83435)
theorem t49308_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,7,2,0,5] [] [] t49308 = true := by
  dsimp only [t49308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83435_ok]
  decide +kernel
def t49307 : CertTree := (.dual 2 [(1,p 0x132528162108),(1,p 0x162108)] [])
theorem t49307_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,7,2,0,5] [] [] t49307 = true := by
  decide +kernel
def t49306 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t49306_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,7,2,0,5] [8] [] t49306 = true := by
  decide +kernel
def t49305 : CertTree := (.conflictDup 4 6 8 10)
theorem t49305_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,0,2,8,5] [] [] t49305 = true := by
  decide +kernel
def t49304 : CertTree := (.branch false t83431 [(2,t83432),(3,t83433),(8,t83434)])
theorem t49304_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,8,2,0,5] [] [] t49304 = true := by
  dsimp only [t49304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83431_ok,t83432_ok,t83433_ok,t83434_ok]
  decide +kernel
def t49303 : CertTree := (.branch false t83427 [(2,t83428),(6,t83429),(8,t83430)])
theorem t49303_ok : checkTreeNode 11 72 9 [1,3,0,8,7,6,0,2,0,5] [] [] t49303 = true := by
  dsimp only [t49303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83427_ok,t83428_ok,t83429_ok,t83430_ok]
  decide +kernel
def t49302 : CertTree := (.branch false t83423 [(3,t83424),(6,t83425),(8,t83426)])
theorem t49302_ok : checkTreeNode 11 72 9 [1,3,8,0,7,6,0,2,0,5] [] [] t49302 = true := by
  dsimp only [t49302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83423_ok,t83424_ok,t83425_ok,t83426_ok]
  decide +kernel
def t49301 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49301_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,0,2,0,5] [8] [] t49301 = true := by
  decide +kernel
def t49300 : CertTree := (.branch false t83419 [(2,t83420),(4,t83421),(6,t83422)])
theorem t49300_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,0,2,8,5] [] [] t49300 = true := by
  dsimp only [t49300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83419_ok,t83420_ok,t83421_ok,t83422_ok]
  decide +kernel
def t49299 : CertTree := (.branch false t83415 [(2,t83416),(4,t83417),(8,t83418)])
theorem t49299_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,8,2,0,5] [] [] t49299 = true := by
  dsimp only [t49299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83415_ok,t83416_ok,t83417_ok,t83418_ok]
  decide +kernel
def t49298 : CertTree := (.branch false t83411 [(2,t83412),(6,t83413),(8,t83414)])
theorem t49298_ok : checkTreeNode 11 72 9 [1,3,0,7,8,6,0,2,0,5] [] [] t49298 = true := by
  dsimp only [t49298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83411_ok,t83412_ok,t83413_ok,t83414_ok]
  decide +kernel
def t49297 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49297_ok : checkTreeNode 11 72 9 [1,3,8,7,0,6,0,2,0,5] [] [] t49297 = true := by
  decide +kernel
def t49296 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49296_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,0,2,0,5] [8] [] t49296 = true := by
  decide +kernel
def t49295 : CertTree := (.conflictDup 1 3 7 9)
theorem t49295_ok : checkTreeNode 11 72 9 [1,3,7,0,0,6,0,2,8,5] [] [] t49295 = true := by
  decide +kernel
def t49294 : CertTree := (.conflictDup 1 3 6 8)
theorem t49294_ok : checkTreeNode 11 72 9 [1,3,7,0,0,6,8,2,0,5] [] [] t49294 = true := by
  decide +kernel
def t49293 : CertTree := (.branch false t83407 [(3,t83408),(6,t83409),(8,t83410)])
theorem t49293_ok : checkTreeNode 11 72 9 [1,3,7,0,8,6,0,2,0,5] [] [] t49293 = true := by
  dsimp only [t49293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83407_ok,t83408_ok,t83409_ok,t83410_ok]
  decide +kernel
def t49292 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0x2a5250448398314a)] [])
theorem t49292_ok : checkTreeNode 11 72 9 [1,3,7,8,0,6,0,2,0,5] [] [] t49292 = true := by
  decide +kernel
def t49291 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49291_ok : checkTreeNode 11 72 9 [1,3,7,0,0,6,0,2,0,5] [8] [] t49291 = true := by
  decide +kernel
def t49290 : CertTree := (.advance 7 9 t83406)
theorem t49290_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,8,2,7,5] [] [] t49290 = true := by
  dsimp only [t49290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83406_ok]
  decide +kernel
def t49289 : CertTree := (.conflictDup 4 6 7 10)
theorem t49289_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,0,2,7,5] [] [] t49289 = true := by
  decide +kernel
def t49288 : CertTree := (.conflictDup 3 5 7 10)
theorem t49288_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,0,2,7,5] [] [] t49288 = true := by
  decide +kernel
def t49287 : CertTree := (.conflictDup 0 3 8 10)
theorem t49287_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,0,2,7,5] [] [] t49287 = true := by
  decide +kernel
def t49286 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49286_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,2,7,5] [8] [] t49286 = true := by
  decide +kernel
def t49285 : CertTree := (.advance 6 8 t83405)
theorem t49285_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,7,2,8,5] [] [] t49285 = true := by
  dsimp only [t49285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83405_ok]
  decide +kernel
def t49284 : CertTree := (.advance 6 8 t83404)
theorem t49284_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,7,2,0,5] [] [] t49284 = true := by
  dsimp only [t49284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83404_ok]
  decide +kernel
def t49283 : CertTree := (.advance 6 8 t83403)
theorem t49283_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,7,2,0,5] [] [] t49283 = true := by
  dsimp only [t49283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83403_ok]
  decide +kernel
def t49282 : CertTree := (.advance 6 8 t83402)
theorem t49282_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,7,2,0,5] [] [] t49282 = true := by
  dsimp only [t49282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83402_ok]
  decide +kernel
def t49281 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t49281_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,7,2,0,5] [8] [] t49281 = true := by
  decide +kernel
def t49280 : CertTree := (.conflictDup 4 6 8 10)
theorem t49280_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,0,2,8,5] [] [] t49280 = true := by
  decide +kernel
def t49279 : CertTree := (.branch false t83398 [(2,t83399),(3,t83400),(8,t83401)])
theorem t49279_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,8,2,0,5] [] [] t49279 = true := by
  dsimp only [t49279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83398_ok,t83399_ok,t83400_ok,t83401_ok]
  decide +kernel
def t49278 : CertTree := (.branch false t83394 [(2,t83395),(6,t83396),(8,t83397)])
theorem t49278_ok : checkTreeNode 11 72 9 [1,3,0,8,6,7,0,2,0,5] [] [] t49278 = true := by
  dsimp only [t49278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83394_ok,t83395_ok,t83396_ok,t83397_ok]
  decide +kernel
def t49277 : CertTree := (.branch false t83390 [(3,t83391),(6,t83392),(8,t83393)])
theorem t49277_ok : checkTreeNode 11 72 9 [1,3,8,0,6,7,0,2,0,5] [] [] t49277 = true := by
  dsimp only [t49277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83390_ok,t83391_ok,t83392_ok,t83393_ok]
  decide +kernel
def t49276 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49276_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,0,2,0,5] [8] [] t49276 = true := by
  decide +kernel
def t49275 : CertTree := (.conflictDup 3 5 8 10)
theorem t49275_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,0,2,8,5] [] [] t49275 = true := by
  decide +kernel
def t49274 : CertTree := (.branch false t83386 [(2,t83387),(5,t83388),(8,t83389)])
theorem t49274_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,8,2,0,5] [] [] t49274 = true := by
  dsimp only [t49274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83386_ok,t83387_ok,t83388_ok,t83389_ok]
  decide +kernel
def t49273 : CertTree := (.branch false t83382 [(2,t83383),(6,t83384),(8,t83385)])
theorem t49273_ok : checkTreeNode 11 72 9 [1,3,0,7,6,8,0,2,0,5] [] [] t49273 = true := by
  dsimp only [t49273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83382_ok,t83383_ok,t83384_ok,t83385_ok]
  decide +kernel
def t49272 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t49272_ok : checkTreeNode 11 72 9 [1,3,8,7,6,0,0,2,0,5] [] [] t49272 = true := by
  decide +kernel
def t49271 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49271_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,0,2,0,5] [8] [] t49271 = true := by
  decide +kernel
def t49270 : CertTree := (.conflictDup 1 3 7 9)
theorem t49270_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,0,2,8,5] [] [] t49270 = true := by
  decide +kernel
def t49269 : CertTree := (.conflictDup 1 3 6 8)
theorem t49269_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,8,2,0,5] [] [] t49269 = true := by
  decide +kernel
def t49268 : CertTree := (.branch false t83378 [(3,t83379),(6,t83380),(8,t83381)])
theorem t49268_ok : checkTreeNode 11 72 9 [1,3,7,0,6,8,0,2,0,5] [] [] t49268 = true := by
  dsimp only [t49268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83378_ok,t83379_ok,t83380_ok,t83381_ok]
  decide +kernel
def t49267 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t49267_ok : checkTreeNode 11 72 9 [1,3,7,8,6,0,0,2,0,5] [] [] t49267 = true := by
  decide +kernel
def t49266 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49266_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,0,2,0,5] [8] [] t49266 = true := by
  decide +kernel
def t49265 : CertTree := (.advance 7 9 t83377)
theorem t49265_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,8,2,7,5] [] [] t49265 = true := by
  dsimp only [t49265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83377_ok]
  decide +kernel
def t49264 : CertTree := (.advance 7 9 t83376)
theorem t49264_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,0,2,7,5] [] [] t49264 = true := by
  dsimp only [t49264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83376_ok]
  decide +kernel
def t49263 : CertTree := (.conflictDup 3 5 7 10)
theorem t49263_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,0,2,7,5] [] [] t49263 = true := by
  decide +kernel
def t49262 : CertTree := (.conflictDup 0 3 8 10)
theorem t49262_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,0,2,7,5] [] [] t49262 = true := by
  decide +kernel
def t49261 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t49261_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,2,7,5] [8] [] t49261 = true := by
  decide +kernel
def t49260 : CertTree := (.advance 6 8 t83375)
theorem t49260_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,7,2,8,5] [] [] t49260 = true := by
  dsimp only [t49260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83375_ok]
  decide +kernel
def t49259 : CertTree := (.advance 6 8 t83374)
theorem t49259_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,7,2,0,5] [] [] t49259 = true := by
  dsimp only [t49259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83374_ok]
  decide +kernel
def t49258 : CertTree := (.advance 6 8 t83373)
theorem t49258_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,7,2,0,5] [] [] t49258 = true := by
  dsimp only [t49258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83373_ok]
  decide +kernel
def t49257 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e44f18a40a51852882942),(1429,p 0x54a4a089a2948)] [])
theorem t49257_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,7,2,0,5] [] [] t49257 = true := by
  decide +kernel
def t49256 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t49256_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,7,2,0,5] [8] [] t49256 = true := by
  decide +kernel
def t49255 : CertTree := (.branch false t83369 [(2,t83370),(4,t83371),(6,t83372)])
theorem t49255_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,0,2,8,5] [] [] t49255 = true := by
  dsimp only [t49255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83369_ok,t83370_ok,t83371_ok,t83372_ok]
  decide +kernel
def t49254 : CertTree := (.branch false t83365 [(2,t83366),(4,t83367),(8,t83368)])
theorem t49254_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,8,2,0,5] [] [] t49254 = true := by
  dsimp only [t49254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83365_ok,t83366_ok,t83367_ok,t83368_ok]
  decide +kernel
def t49253 : CertTree := (.branch false t83361 [(2,t83362),(6,t83363),(8,t83364)])
theorem t49253_ok : checkTreeNode 11 72 9 [1,3,0,6,8,7,0,2,0,5] [] [] t49253 = true := by
  dsimp only [t49253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83361_ok,t83362_ok,t83363_ok,t83364_ok]
  decide +kernel
def t49252 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0x2a5250448398314a)] [])
theorem t49252_ok : checkTreeNode 11 72 9 [1,3,8,6,0,7,0,2,0,5] [] [] t49252 = true := by
  decide +kernel
def t49251 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49251_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,0,2,0,5] [8] [] t49251 = true := by
  decide +kernel
def t49250 : CertTree := (.conflictDup 3 5 8 10)
theorem t49250_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,0,2,8,5] [] [] t49250 = true := by
  decide +kernel
def t49249 : CertTree := (.branch false t83357 [(2,t83358),(5,t83359),(8,t83360)])
theorem t49249_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,8,2,0,5] [] [] t49249 = true := by
  dsimp only [t49249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83357_ok,t83358_ok,t83359_ok,t83360_ok]
  decide +kernel
def t49248 : CertTree := (.branch false t83353 [(2,t83354),(6,t83355),(8,t83356)])
theorem t49248_ok : checkTreeNode 11 72 9 [1,3,0,6,7,8,0,2,0,5] [] [] t49248 = true := by
  dsimp only [t49248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83353_ok,t83354_ok,t83355_ok,t83356_ok]
  decide +kernel
def t49247 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t49247_ok : checkTreeNode 11 72 9 [1,3,8,6,7,0,0,2,0,5] [] [] t49247 = true := by
  decide +kernel
def t49246 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49246_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,0,2,0,5] [8] [] t49246 = true := by
  decide +kernel
def t24979 : CertTree := (.branch false t49311 [(2,t49312),(3,t49313),(4,t49314),(6,t49315)])
theorem t24979_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,0,2,7,5] [] [] t24979 = true := by
  dsimp only [t24979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49311_ok,t49312_ok,t49313_ok,t49314_ok,t49315_ok]
  decide +kernel
def t24978 : CertTree := (.branch false t49306 [(2,t49307),(3,t49308),(4,t49309),(8,t49310)])
theorem t24978_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,7,2,0,5] [] [] t24978 = true := by
  dsimp only [t24978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49306_ok,t49307_ok,t49308_ok,t49309_ok,t49310_ok]
  decide +kernel
def t24977 : CertTree := (.branch false t49301 [(2,t49302),(3,t49303),(6,t49304),(8,t49305)])
theorem t24977_ok : checkTreeNode 11 72 8 [1,3,0,0,7,6,0,2,0,5] [] [] t24977 = true := by
  dsimp only [t24977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49301_ok,t49302_ok,t49303_ok,t49304_ok,t49305_ok]
  decide +kernel
def t24976 : CertTree := (.branch false t49296 [(2,t49297),(4,t49298),(6,t49299),(8,t49300)])
theorem t24976_ok : checkTreeNode 11 72 8 [1,3,0,7,0,6,0,2,0,5] [] [] t24976 = true := by
  dsimp only [t24976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49296_ok,t49297_ok,t49298_ok,t49299_ok,t49300_ok]
  decide +kernel
def t24975 : CertTree := (.branch false t49291 [(3,t49292),(4,t49293),(6,t49294),(8,t49295)])
theorem t24975_ok : checkTreeNode 11 72 8 [1,3,7,0,0,6,0,2,0,5] [] [] t24975 = true := by
  dsimp only [t24975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49291_ok,t49292_ok,t49293_ok,t49294_ok,t49295_ok]
  decide +kernel
def t24974 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t24974_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,0,2,0,5] [7] [] t24974 = true := by
  decide +kernel
def t24973 : CertTree := (.branch false t49286 [(2,t49287),(3,t49288),(5,t49289),(6,t49290)])
theorem t24973_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,2,7,5] [] [] t24973 = true := by
  dsimp only [t24973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49286_ok,t49287_ok,t49288_ok,t49289_ok,t49290_ok]
  decide +kernel
def t24972 : CertTree := (.branch false t49281 [(2,t49282),(3,t49283),(5,t49284),(8,t49285)])
theorem t24972_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,7,2,0,5] [] [] t24972 = true := by
  dsimp only [t24972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49281_ok,t49282_ok,t49283_ok,t49284_ok,t49285_ok]
  decide +kernel
def t24971 : CertTree := (.branch false t49276 [(2,t49277),(3,t49278),(6,t49279),(8,t49280)])
theorem t24971_ok : checkTreeNode 11 72 8 [1,3,0,0,6,7,0,2,0,5] [] [] t24971 = true := by
  dsimp only [t24971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49276_ok,t49277_ok,t49278_ok,t49279_ok,t49280_ok]
  decide +kernel
def t24970 : CertTree := (.branch false t49271 [(2,t49272),(5,t49273),(6,t49274),(8,t49275)])
theorem t24970_ok : checkTreeNode 11 72 8 [1,3,0,7,6,0,0,2,0,5] [] [] t24970 = true := by
  dsimp only [t24970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49271_ok,t49272_ok,t49273_ok,t49274_ok,t49275_ok]
  decide +kernel
def t24969 : CertTree := (.branch false t49266 [(3,t49267),(5,t49268),(6,t49269),(8,t49270)])
theorem t24969_ok : checkTreeNode 11 72 8 [1,3,7,0,6,0,0,2,0,5] [] [] t24969 = true := by
  dsimp only [t24969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49266_ok,t49267_ok,t49268_ok,t49269_ok,t49270_ok]
  decide +kernel
def t24968 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t24968_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,2,0,5] [7] [] t24968 = true := by
  decide +kernel
def t24967 : CertTree := (.branch false t49261 [(2,t49262),(4,t49263),(5,t49264),(6,t49265)])
theorem t24967_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,0,2,7,5] [] [] t24967 = true := by
  dsimp only [t24967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49261_ok,t49262_ok,t49263_ok,t49264_ok,t49265_ok]
  decide +kernel
def t24966 : CertTree := (.branch false t49256 [(2,t49257),(4,t49258),(5,t49259),(8,t49260)])
theorem t24966_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,7,2,0,5] [] [] t24966 = true := by
  dsimp only [t24966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49256_ok,t49257_ok,t49258_ok,t49259_ok,t49260_ok]
  decide +kernel
def t24965 : CertTree := (.branch false t49251 [(2,t49252),(4,t49253),(6,t49254),(8,t49255)])
theorem t24965_ok : checkTreeNode 11 72 8 [1,3,0,6,0,7,0,2,0,5] [] [] t24965 = true := by
  dsimp only [t24965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49251_ok,t49252_ok,t49253_ok,t49254_ok,t49255_ok]
  decide +kernel
def t24964 : CertTree := (.branch false t49246 [(2,t49247),(5,t49248),(6,t49249),(8,t49250)])
theorem t24964_ok : checkTreeNode 11 72 8 [1,3,0,6,7,0,0,2,0,5] [] [] t24964 = true := by
  dsimp only [t24964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49246_ok,t49247_ok,t49248_ok,t49249_ok,t49250_ok]
  decide +kernel
def t24963 : CertTree := (.dual 5 [(1,p 0x2a52504d13462902946)] [])
theorem t24963_ok : checkTreeNode 11 72 8 [1,3,7,6,0,0,0,2,0,5] [] [] t24963 = true := by
  decide +kernel
def t24962 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t24962_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,0,2,0,5] [7] [] t24962 = true := by
  decide +kernel
def t10057 : CertTree := (.branch false t24974 [(2,t24975),(3,t24976),(4,t24977),(6,t24978),(8,t24979)])
theorem t10057_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,0,2,0,5] [] [] t10057 = true := by
  dsimp only [t10057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24974_ok,t24975_ok,t24976_ok,t24977_ok,t24978_ok,t24979_ok]
  decide +kernel
def t10056 : CertTree := (.branch false t24968 [(2,t24969),(3,t24970),(5,t24971),(6,t24972),(8,t24973)])
theorem t10056_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,0,2,0,5] [] [] t10056 = true := by
  dsimp only [t10056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24968_ok,t24969_ok,t24970_ok,t24971_ok,t24972_ok,t24973_ok]
  decide +kernel
def t10055 : CertTree := (.branch false t24962 [(2,t24963),(4,t24964),(5,t24965),(6,t24966),(8,t24967)])
theorem t10055_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,0,2,0,5] [] [] t10055 = true := by
  dsimp only [t10055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24962_ok,t24963_ok,t24964_ok,t24965_ok,t24966_ok,t24967_ok]
  decide +kernel
end Pure11L72
