import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226597 : CertTree := (.conflictDup 0 3 5 9)
theorem t226597_ok : checkTreeNode 11 72 16 [1,13,10,8,9,3,15,4,2,5] [] [] t226597 = true := by
  decide +kernel
def t226596 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226596_ok : checkTreeNode 11 72 16 [1,13,10,8,9,3,0,4,2,5] [15] [] t226596 = true := by
  decide +kernel
def t222088 : CertTree := (.branch false t226596 [(6,t226597)])
theorem t222088_ok : checkTreeNode 11 72 15 [1,13,10,8,9,3,0,4,2,5] [] [] t222088 = true := by
  dsimp only [t222088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226596_ok,t226597_ok]
  decide +kernel
def t211550 : CertTree := (.conflictDup 3 5 6 8)
theorem t211550_ok : checkTreeNode 11 72 14 [1,0,10,8,9,3,13,4,2,5] [] [] t211550 = true := by
  decide +kernel
def t211549 : CertTree := (.advance 0 2 t222088)
theorem t211549_ok : checkTreeNode 11 72 14 [1,13,10,8,9,3,0,4,2,5] [] [] t211549 = true := by
  dsimp only [t211549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222088_ok]
  decide +kernel
def t211548 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211548_ok : checkTreeNode 11 72 14 [1,0,10,8,9,3,0,4,2,5] [13] [] t211548 = true := by
  decide +kernel
def t211547 : CertTree := (.conflictDup 3 5 5 8)
theorem t211547_ok : checkTreeNode 11 72 14 [1,9,0,8,12,3,13,4,2,5] [] [] t211547 = true := by
  decide +kernel
def t211546 : CertTree := (.conflictDup 0 3 3 6)
theorem t211546_ok : checkTreeNode 11 72 14 [1,9,13,8,12,3,0,4,2,5] [] [] t211546 = true := by
  decide +kernel
def t211545 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t211545_ok : checkTreeNode 11 72 14 [1,9,0,8,12,3,0,4,2,5] [13] [] t211545 = true := by
  decide +kernel
def t211544 : CertTree := (.conflictDup 0 3 5 9)
theorem t211544_ok : checkTreeNode 11 72 14 [1,9,12,8,0,3,13,4,2,5] [] [] t211544 = true := by
  decide +kernel
def t211543 : CertTree := (.conflictDup 1 3 3 5)
theorem t211543_ok : checkTreeNode 11 72 14 [1,9,12,8,13,3,0,4,2,5] [] [] t211543 = true := by
  decide +kernel
def t211542 : CertTree := (.dual 1 [] [])
theorem t211542_ok : checkTreeNode 11 72 14 [1,9,12,8,0,3,0,4,2,5] [13] [] t211542 = true := by
  decide +kernel
def t211541 : CertTree := (.conflictDup 3 5 6 9)
theorem t211541_ok : checkTreeNode 11 72 14 [1,0,8,10,9,3,13,4,2,5] [] [] t211541 = true := by
  decide +kernel
def t211540 : CertTree := (.conflictDup 0 3 3 6)
theorem t211540_ok : checkTreeNode 11 72 14 [1,13,8,10,9,3,0,4,2,5] [] [] t211540 = true := by
  decide +kernel
def t211539 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211539_ok : checkTreeNode 11 72 14 [1,0,8,10,9,3,0,4,2,5] [13] [] t211539 = true := by
  decide +kernel
def t190847 : CertTree := (.branch false t211548 [(1,t211549),(6,t211550)])
theorem t190847_ok : checkTreeNode 11 72 13 [1,0,10,8,9,3,0,4,2,5] [] [] t190847 = true := by
  dsimp only [t190847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211548_ok,t211549_ok,t211550_ok]
  decide +kernel
def t190846 : CertTree := (.conflictDup 3 5 6 9)
theorem t190846_ok : checkTreeNode 11 72 13 [1,0,9,8,10,3,12,4,2,5] [] [] t190846 = true := by
  decide +kernel
def t190845 : CertTree := (.conflictDup 0 2 4 6)
theorem t190845_ok : checkTreeNode 11 72 13 [1,12,9,8,10,3,0,4,2,5] [] [] t190845 = true := by
  decide +kernel
def t190844 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190844_ok : checkTreeNode 11 72 13 [1,0,9,8,10,3,0,4,2,5] [12] [] t190844 = true := by
  decide +kernel
def t190843 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t190843_ok : checkTreeNode 11 72 13 [1,9,0,8,0,3,12,4,2,5] [] [] t190843 = true := by
  decide +kernel
def t190842 : CertTree := (.branch false t211545 [(2,t211546),(6,t211547)])
theorem t190842_ok : checkTreeNode 11 72 13 [1,9,0,8,12,3,0,4,2,5] [] [] t190842 = true := by
  dsimp only [t190842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211545_ok,t211546_ok,t211547_ok]
  decide +kernel
def t190841 : CertTree := (.branch false t211542 [(4,t211543),(6,t211544)])
theorem t190841_ok : checkTreeNode 11 72 13 [1,9,12,8,0,3,0,4,2,5] [] [] t190841 = true := by
  dsimp only [t190841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211542_ok,t211543_ok,t211544_ok]
  decide +kernel
def t190840 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t190840_ok : checkTreeNode 11 72 13 [1,9,0,8,0,3,0,4,2,5] [12] [] t190840 = true := by
  decide +kernel
def t190839 : CertTree := (.branch false t211539 [(1,t211540),(6,t211541)])
theorem t190839_ok : checkTreeNode 11 72 13 [1,0,8,10,9,3,0,4,2,5] [] [] t190839 = true := by
  dsimp only [t190839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211539_ok,t211540_ok,t211541_ok]
  decide +kernel
def t190838 : CertTree := (.conflictDup 3 5 5 8)
theorem t190838_ok : checkTreeNode 11 72 13 [1,0,8,9,10,3,12,4,2,5] [] [] t190838 = true := by
  decide +kernel
def t190837 : CertTree := (.conflictDup 0 2 4 6)
theorem t190837_ok : checkTreeNode 11 72 13 [1,12,8,9,10,3,0,4,2,5] [] [] t190837 = true := by
  decide +kernel
def t190836 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190836_ok : checkTreeNode 11 72 13 [1,0,8,9,10,3,0,4,2,5] [12] [] t190836 = true := by
  decide +kernel
def t190835 : CertTree := (.conflictDup 3 5 6 9)
theorem t190835_ok : checkTreeNode 11 72 13 [1,0,5,10,8,3,12,4,2,7] [] [] t190835 = true := by
  decide +kernel
def t190834 : CertTree := (.conflictDup 0 2 7 10)
theorem t190834_ok : checkTreeNode 11 72 13 [1,12,5,10,8,3,0,4,2,7] [] [] t190834 = true := by
  decide +kernel
def t190833 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190833_ok : checkTreeNode 11 72 13 [1,0,5,10,8,3,0,4,2,7] [12] [] t190833 = true := by
  decide +kernel
def t161162 : CertTree := (.advance 4 6 t190847)
theorem t161162_ok : checkTreeNode 11 72 12 [1,0,10,8,9,3,0,4,2,5] [] [] t161162 = true := by
  dsimp only [t161162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190847_ok]
  decide +kernel
def t161161 : CertTree := (.branch false t190844 [(1,t190845),(6,t190846)])
theorem t161161_ok : checkTreeNode 11 72 12 [1,0,9,8,10,3,0,4,2,5] [] [] t161161 = true := by
  dsimp only [t161161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190844_ok,t190845_ok,t190846_ok]
  decide +kernel
def t161160 : CertTree := (.branch false t190840 [(2,t190841),(4,t190842),(6,t190843)])
theorem t161160_ok : checkTreeNode 11 72 12 [1,9,0,8,0,3,0,4,2,5] [] [] t161160 = true := by
  dsimp only [t161160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190840_ok,t190841_ok,t190842_ok,t190843_ok]
  decide +kernel
def t161159 : CertTree := (.advance 4 6 t190839)
theorem t161159_ok : checkTreeNode 11 72 12 [1,0,8,10,9,3,0,4,2,5] [] [] t161159 = true := by
  dsimp only [t161159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190839_ok]
  decide +kernel
def t161158 : CertTree := (.branch false t190836 [(1,t190837),(6,t190838)])
theorem t161158_ok : checkTreeNode 11 72 12 [1,0,8,9,10,3,0,4,2,5] [] [] t161158 = true := by
  dsimp only [t161158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190836_ok,t190837_ok,t190838_ok]
  decide +kernel
def t161157 : CertTree := (.branch false t190833 [(1,t190834),(6,t190835)])
theorem t161157_ok : checkTreeNode 11 72 12 [1,0,5,10,8,3,0,4,2,7] [] [] t161157 = true := by
  dsimp only [t161157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190833_ok,t190834_ok,t190835_ok]
  decide +kernel
def t124817 : CertTree := (.conflictDup 3 5 5 8)
theorem t124817_ok : checkTreeNode 11 72 11 [1,0,0,8,9,3,10,4,2,5] [] [] t124817 = true := by
  decide +kernel
def t124816 : CertTree := (.advance 7 10 t161162)
theorem t124816_ok : checkTreeNode 11 72 11 [1,0,10,8,9,3,0,4,2,5] [] [] t124816 = true := by
  dsimp only [t124816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161162_ok]
  decide +kernel
def t124815 : CertTree := (.conflictDup 0 2 7 10)
theorem t124815_ok : checkTreeNode 11 72 11 [1,10,0,8,9,3,0,4,2,5] [] [] t124815 = true := by
  decide +kernel
def t124814 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t124814_ok : checkTreeNode 11 72 11 [1,0,0,8,9,3,0,4,2,5] [10] [] t124814 = true := by
  decide +kernel
def t124813 : CertTree := (.conflictDup 2 4 5 8)
theorem t124813_ok : checkTreeNode 11 72 11 [1,0,9,8,0,3,10,4,2,5] [] [] t124813 = true := by
  decide +kernel
def t124812 : CertTree := (.advance 7 10 t161161)
theorem t124812_ok : checkTreeNode 11 72 11 [1,0,9,8,10,3,0,4,2,5] [] [] t124812 = true := by
  dsimp only [t124812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161161_ok]
  decide +kernel
def t124811 : CertTree := (.conflictDup 0 2 7 10)
theorem t124811_ok : checkTreeNode 11 72 11 [1,10,9,8,0,3,0,4,2,5] [] [] t124811 = true := by
  decide +kernel
def t124810 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124810_ok : checkTreeNode 11 72 11 [1,0,9,8,0,3,0,4,2,5] [10] [] t124810 = true := by
  decide +kernel
def t124809 : CertTree := (.advance 7 10 t161160)
theorem t124809_ok : checkTreeNode 11 72 11 [1,9,0,8,0,3,0,4,2,5] [] [] t124809 = true := by
  dsimp only [t124809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161160_ok]
  decide +kernel
def t124808 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t124808_ok : checkTreeNode 11 72 11 [1,0,8,0,9,3,10,4,2,5] [] [] t124808 = true := by
  decide +kernel
def t124807 : CertTree := (.advance 7 10 t161159)
theorem t124807_ok : checkTreeNode 11 72 11 [1,0,8,10,9,3,0,4,2,5] [] [] t124807 = true := by
  dsimp only [t124807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161159_ok]
  decide +kernel
def t124806 : CertTree := (.conflictDup 0 2 7 10)
theorem t124806_ok : checkTreeNode 11 72 11 [1,10,8,0,9,3,0,4,2,5] [] [] t124806 = true := by
  decide +kernel
def t124805 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124805_ok : checkTreeNode 11 72 11 [1,0,8,0,9,3,0,4,2,5] [10] [] t124805 = true := by
  decide +kernel
def t124804 : CertTree := (.conflictDup 2 4 5 8)
theorem t124804_ok : checkTreeNode 11 72 11 [1,0,8,9,0,3,10,4,2,5] [] [] t124804 = true := by
  decide +kernel
def t124803 : CertTree := (.advance 7 10 t161158)
theorem t124803_ok : checkTreeNode 11 72 11 [1,0,8,9,10,3,0,4,2,5] [] [] t124803 = true := by
  dsimp only [t124803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161158_ok]
  decide +kernel
def t124802 : CertTree := (.conflictDup 0 2 7 10)
theorem t124802_ok : checkTreeNode 11 72 11 [1,10,8,9,0,3,0,4,2,5] [] [] t124802 = true := by
  decide +kernel
def t124801 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124801_ok : checkTreeNode 11 72 11 [1,0,8,9,0,3,0,4,2,5] [10] [] t124801 = true := by
  decide +kernel
def t124800 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124800_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,10,4,2,9] [] [] t124800 = true := by
  decide +kernel
def t124799 : CertTree := (.conflictDup 3 5 7 10)
theorem t124799_ok : checkTreeNode 11 72 11 [1,7,0,5,10,3,0,4,2,9] [] [] t124799 = true := by
  decide +kernel
def t124798 : CertTree := (.conflictDup 2 4 7 10)
theorem t124798_ok : checkTreeNode 11 72 11 [1,7,10,5,0,3,0,4,2,9] [] [] t124798 = true := by
  decide +kernel
def t124797 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124797_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,0,4,2,9] [10] [] t124797 = true := by
  decide +kernel
def t124796 : CertTree := (.conflictDup 4 6 8 10)
theorem t124796_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,0,4,2,10] [] [] t124796 = true := by
  decide +kernel
def t124795 : CertTree := (.conflictDup 3 5 6 8)
theorem t124795_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,10,4,2,0] [] [] t124795 = true := by
  decide +kernel
def t124794 : CertTree := (.conflictDup 1 3 3 6)
theorem t124794_ok : checkTreeNode 11 72 11 [1,7,10,5,9,3,0,4,2,0] [] [] t124794 = true := by
  decide +kernel
def t124793 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t124793_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,0,4,2,0] [10] [] t124793 = true := by
  decide +kernel
def t124792 : CertTree := (.conflictDup 5 7 7 10)
theorem t124792_ok : checkTreeNode 11 72 11 [1,0,5,0,8,3,10,4,2,7] [] [] t124792 = true := by
  decide +kernel
def t124791 : CertTree := (.advance 4 6 t161157)
theorem t124791_ok : checkTreeNode 11 72 11 [1,0,5,10,8,3,0,4,2,7] [] [] t124791 = true := by
  dsimp only [t124791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161157_ok]
  decide +kernel
def t124790 : CertTree := (.conflictDup 0 2 4 6)
theorem t124790_ok : checkTreeNode 11 72 11 [1,10,5,0,8,3,0,4,2,7] [] [] t124790 = true := by
  decide +kernel
def t124789 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124789_ok : checkTreeNode 11 72 11 [1,0,5,0,8,3,0,4,2,7] [10] [] t124789 = true := by
  decide +kernel
def t85897 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t85897_ok : checkTreeNode 11 72 10 [1,0,0,8,0,3,9,4,2,5] [] [] t85897 = true := by
  decide +kernel
def t85896 : CertTree := (.branch false t124814 [(1,t124815),(2,t124816),(6,t124817)])
theorem t85896_ok : checkTreeNode 11 72 10 [1,0,0,8,9,3,0,4,2,5] [] [] t85896 = true := by
  dsimp only [t85896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124814_ok,t124815_ok,t124816_ok,t124817_ok]
  decide +kernel
def t85895 : CertTree := (.branch false t124810 [(1,t124811),(4,t124812),(6,t124813)])
theorem t85895_ok : checkTreeNode 11 72 10 [1,0,9,8,0,3,0,4,2,5] [] [] t85895 = true := by
  dsimp only [t85895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124810_ok,t124811_ok,t124812_ok,t124813_ok]
  decide +kernel
def t85894 : CertTree := (.advance 0 2 t124809)
theorem t85894_ok : checkTreeNode 11 72 10 [1,9,0,8,0,3,0,4,2,5] [] [] t85894 = true := by
  dsimp only [t85894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124809_ok]
  decide +kernel
def t85893 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85893_ok : checkTreeNode 11 72 10 [1,0,0,8,0,3,0,4,2,5] [9] [] t85893 = true := by
  decide +kernel
def t85892 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t85892_ok : checkTreeNode 11 72 10 [1,0,8,0,0,3,9,4,2,5] [] [] t85892 = true := by
  decide +kernel
def t85891 : CertTree := (.branch false t124805 [(1,t124806),(3,t124807),(6,t124808)])
theorem t85891_ok : checkTreeNode 11 72 10 [1,0,8,0,9,3,0,4,2,5] [] [] t85891 = true := by
  dsimp only [t85891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124805_ok,t124806_ok,t124807_ok,t124808_ok]
  decide +kernel
def t85890 : CertTree := (.branch false t124801 [(1,t124802),(4,t124803),(6,t124804)])
theorem t85890_ok : checkTreeNode 11 72 10 [1,0,8,9,0,3,0,4,2,5] [] [] t85890 = true := by
  dsimp only [t85890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124801_ok,t124802_ok,t124803_ok,t124804_ok]
  decide +kernel
def t85889 : CertTree := (.dual 5 [(1,p 0x4c83986922106),(3,p 0x162108)] [])
theorem t85889_ok : checkTreeNode 11 72 10 [1,9,8,0,0,3,0,4,2,5] [] [] t85889 = true := by
  decide +kernel
def t85888 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t85888_ok : checkTreeNode 11 72 10 [1,0,8,0,0,3,0,4,2,5] [9] [] t85888 = true := by
  decide +kernel
def t85887 : CertTree := (.branch false t124797 [(2,t124798),(4,t124799),(6,t124800)])
theorem t85887_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,0,4,2,9] [] [] t85887 = true := by
  dsimp only [t85887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124797_ok,t124798_ok,t124799_ok,t124800_ok]
  decide +kernel
def t85886 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t85886_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,9,4,2,0] [] [] t85886 = true := by
  decide +kernel
def t85885 : CertTree := (.branch false t124793 [(2,t124794),(6,t124795),(9,t124796)])
theorem t85885_ok : checkTreeNode 11 72 10 [1,7,0,5,9,3,0,4,2,0] [] [] t85885 = true := by
  dsimp only [t85885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124793_ok,t124794_ok,t124795_ok,t124796_ok]
  decide +kernel
def t85884 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t85884_ok : checkTreeNode 11 72 10 [1,7,9,5,0,3,0,4,2,0] [] [] t85884 = true := by
  decide +kernel
def t85883 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t85883_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,0,4,2,0] [9] [] t85883 = true := by
  decide +kernel
def t85882 : CertTree := (.branch false t124789 [(1,t124790),(3,t124791),(6,t124792)])
theorem t85882_ok : checkTreeNode 11 72 10 [1,0,5,0,8,3,0,4,2,7] [] [] t85882 = true := by
  dsimp only [t85882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124789_ok,t124790_ok,t124791_ok,t124792_ok]
  decide +kernel
def t51535 : CertTree := (.conflictDup 5 7 7 10)
theorem t51535_ok : checkTreeNode 11 72 9 [1,0,0,0,0,3,8,4,2,5] [] [] t51535 = true := by
  decide +kernel
def t51534 : CertTree := (.conflictDup 4 6 7 10)
theorem t51534_ok : checkTreeNode 11 72 9 [1,0,0,0,8,3,0,4,2,5] [] [] t51534 = true := by
  decide +kernel
def t51533 : CertTree := (.branch false t85893 [(1,t85894),(2,t85895),(4,t85896),(6,t85897)])
theorem t51533_ok : checkTreeNode 11 72 9 [1,0,0,8,0,3,0,4,2,5] [] [] t51533 = true := by
  dsimp only [t51533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85893_ok,t85894_ok,t85895_ok,t85896_ok,t85897_ok]
  decide +kernel
def t51532 : CertTree := (.branch false t85888 [(1,t85889),(3,t85890),(4,t85891),(6,t85892)])
theorem t51532_ok : checkTreeNode 11 72 9 [1,0,8,0,0,3,0,4,2,5] [] [] t51532 = true := by
  dsimp only [t51532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85888_ok,t85889_ok,t85890_ok,t85891_ok,t85892_ok]
  decide +kernel
def t51531 : CertTree := (.dual 1 [(1,p 0x739c59218c6)] [])
theorem t51531_ok : checkTreeNode 11 72 9 [1,8,0,0,0,3,0,4,2,5] [] [] t51531 = true := by
  decide +kernel
def t51530 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t51530_ok : checkTreeNode 11 72 9 [1,0,0,0,0,3,0,4,2,5] [8] [] t51530 = true := by
  decide +kernel
def t51529 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t51529_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,8,4,2,7] [] [] t51529 = true := by
  decide +kernel
def t51528 : CertTree := (.conflictDup 3 5 7 10)
theorem t51528_ok : checkTreeNode 11 72 9 [1,0,0,5,8,3,0,4,2,7] [] [] t51528 = true := by
  decide +kernel
def t51527 : CertTree := (.conflictDup 2 4 7 10)
theorem t51527_ok : checkTreeNode 11 72 9 [1,0,8,5,0,3,0,4,2,7] [] [] t51527 = true := by
  decide +kernel
def t51526 : CertTree := (.conflictDup 0 2 8 10)
theorem t51526_ok : checkTreeNode 11 72 9 [1,8,0,5,0,3,0,4,2,7] [] [] t51526 = true := by
  decide +kernel
def t51525 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51525_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,0,4,2,7] [8] [] t51525 = true := by
  decide +kernel
def t51524 : CertTree := (.branch false t85883 [(2,t85884),(4,t85885),(6,t85886),(9,t85887)])
theorem t51524_ok : checkTreeNode 11 72 9 [1,7,0,5,0,3,0,4,2,0] [] [] t51524 = true := by
  dsimp only [t51524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85883_ok,t85884_ok,t85885_ok,t85886_ok,t85887_ok]
  decide +kernel
def t51523 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t51523_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,8,4,2,7] [] [] t51523 = true := by
  decide +kernel
def t51522 : CertTree := (.advance 8 10 t85882)
theorem t51522_ok : checkTreeNode 11 72 9 [1,0,5,0,8,3,0,4,2,7] [] [] t51522 = true := by
  dsimp only [t51522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85882_ok]
  decide +kernel
def t51521 : CertTree := (.conflictDup 2 4 7 10)
theorem t51521_ok : checkTreeNode 11 72 9 [1,0,5,8,0,3,0,4,2,7] [] [] t51521 = true := by
  decide +kernel
def t51520 : CertTree := (.conflictDup 0 2 8 10)
theorem t51520_ok : checkTreeNode 11 72 9 [1,8,5,0,0,3,0,4,2,7] [] [] t51520 = true := by
  decide +kernel
def t51519 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t51519_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,0,4,2,7] [8] [] t51519 = true := by
  decide +kernel
def t51518 : CertTree := (.conflictDup 4 6 8 10)
theorem t51518_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,0,4,2,8] [] [] t51518 = true := by
  decide +kernel
def t51517 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t51517_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,8,4,2,0] [] [] t51517 = true := by
  decide +kernel
def t51516 : CertTree := (.dual 10003 [(1429,p 0x2a529229482649cc1ce5122082),(714,p 0x2a529229480a1082)] [])
theorem t51516_ok : checkTreeNode 11 72 9 [1,0,5,8,7,3,0,4,2,0] [] [] t51516 = true := by
  decide +kernel
def t51515 : CertTree := (.dual 8 [(1,p 0xa94a48a520992730839468c41842082102),(5,p 0x5294)] [])
theorem t51515_ok : checkTreeNode 11 72 9 [1,8,5,0,7,3,0,4,2,0] [] [] t51515 = true := by
  decide +kernel
def t51514 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51514_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,0,4,2,0] [8] [] t51514 = true := by
  decide +kernel
def t26432 : CertTree := (.branch false t51530 [(1,t51531),(2,t51532),(3,t51533),(4,t51534),(6,t51535)])
theorem t26432_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,0,4,2,5] [] [] t26432 = true := by
  dsimp only [t26432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51530_ok,t51531_ok,t51532_ok,t51533_ok,t51534_ok,t51535_ok]
  decide +kernel
def t26431 : CertTree := (.dual 10 [(1,p 0x2a49cc24e51a68e1882),(1,p 0x1638a1082),(2,p 0x1238a1082),(1,p 0x18c6)] [])
theorem t26431_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,0,4,2,7] [] [] t26431 = true := by
  decide +kernel
def t26430 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26430_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,7,4,2,0] [] [] t26430 = true := by
  decide +kernel
def t26429 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26429_ok : checkTreeNode 11 72 8 [1,0,0,7,5,3,0,4,2,0] [] [] t26429 = true := by
  decide +kernel
def t26428 : CertTree := (.dual 10003 [(179,p 0x15294914a41528e612728f18831a3082),(714,p 0x15294914a41528e612728d1883122082),(1964,p 0x2a529210840a1082),(1607,p 0x5294)] [])
theorem t26428_ok : checkTreeNode 11 72 8 [1,0,7,0,5,3,0,4,2,0] [] [] t26428 = true := by
  decide +kernel
def t26427 : CertTree := (.conflictDup 0 2 4 6)
theorem t26427_ok : checkTreeNode 11 72 8 [1,7,0,0,5,3,0,4,2,0] [] [] t26427 = true := by
  decide +kernel
def t26426 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t26426_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,0,4,2,0] [7] [] t26426 = true := by
  decide +kernel
def t26425 : CertTree := (.branch false t51525 [(1,t51526),(2,t51527),(4,t51528),(6,t51529)])
theorem t26425_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,4,2,7] [] [] t26425 = true := by
  dsimp only [t26425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51525_ok,t51526_ok,t51527_ok,t51528_ok,t51529_ok]
  decide +kernel
def t26424 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t26424_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,7,4,2,0] [] [] t26424 = true := by
  decide +kernel
def t26423 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26423_ok : checkTreeNode 11 72 8 [1,0,0,5,7,3,0,4,2,0] [] [] t26423 = true := by
  decide +kernel
def t26422 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t26422_ok : checkTreeNode 11 72 8 [1,0,7,5,0,3,0,4,2,0] [] [] t26422 = true := by
  decide +kernel
def t26421 : CertTree := (.advance 0 2 t51524)
theorem t26421_ok : checkTreeNode 11 72 8 [1,7,0,5,0,3,0,4,2,0] [] [] t26421 = true := by
  dsimp only [t26421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51524_ok]
  decide +kernel
def t26420 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t26420_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,4,2,0] [7] [] t26420 = true := by
  decide +kernel
def t26419 : CertTree := (.branch false t51519 [(1,t51520),(3,t51521),(4,t51522),(6,t51523)])
theorem t26419_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,4,2,7] [] [] t26419 = true := by
  dsimp only [t26419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51519_ok,t51520_ok,t51521_ok,t51522_ok,t51523_ok]
  decide +kernel
def t26418 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t26418_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,7,4,2,0] [] [] t26418 = true := by
  decide +kernel
def t26417 : CertTree := (.branch false t51514 [(1,t51515),(3,t51516),(6,t51517),(9,t51518)])
theorem t26417_ok : checkTreeNode 11 72 8 [1,0,5,0,7,3,0,4,2,0] [] [] t26417 = true := by
  dsimp only [t26417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51514_ok,t51515_ok,t51516_ok,t51517_ok,t51518_ok]
  decide +kernel
def t26416 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t26416_ok : checkTreeNode 11 72 8 [1,0,5,7,0,3,0,4,2,0] [] [] t26416 = true := by
  decide +kernel
def t26415 : CertTree := (.dual 10002 [(556,p 0x15294914a41324e62268c41842082102),(1388,p 0x54a52452904473986922106),(1389,p 0x15294914a40739c6922106)] [])
theorem t26415_ok : checkTreeNode 11 72 8 [1,7,5,0,0,3,0,4,2,0] [] [] t26415 = true := by
  decide +kernel
def t26414 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t26414_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,4,2,0] [7] [] t26414 = true := by
  decide +kernel
def t10887 : CertTree := (.advance 8 10 t26432)
theorem t10887_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,0,4,2,5] [] [] t10887 = true := by
  dsimp only [t10887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26432_ok]
  decide +kernel
def t10886 : CertTree := (.branch false t26426 [(1,t26427),(2,t26428),(3,t26429),(6,t26430),(9,t26431)])
theorem t10886_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,0,4,2,0] [] [] t10886 = true := by
  dsimp only [t10886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26426_ok,t26427_ok,t26428_ok,t26429_ok,t26430_ok,t26431_ok]
  decide +kernel
def t10885 : CertTree := (.branch false t26420 [(1,t26421),(2,t26422),(4,t26423),(6,t26424),(9,t26425)])
theorem t10885_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,0,4,2,0] [] [] t10885 = true := by
  dsimp only [t10885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26420_ok,t26421_ok,t26422_ok,t26423_ok,t26424_ok,t26425_ok]
  decide +kernel
def t10884 : CertTree := (.branch false t26414 [(1,t26415),(3,t26416),(4,t26417),(6,t26418),(9,t26419)])
theorem t10884_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,0,4,2,0] [] [] t10884 = true := by
  dsimp only [t10884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26414_ok,t26415_ok,t26416_ok,t26417_ok,t26418_ok,t26419_ok]
  decide +kernel
def t3475 : CertTree := (.advance 7 9 t10887)
theorem t3475_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,4,2,5] [] [] t3475 = true := by
  dsimp only [t3475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10887_ok]
  decide +kernel
def t3474 : CertTree := (.dual 30 [(1,p 0x2a5292294814a38a51889e6962882),(2,p 0x15294914a40a51c79a5922082),(2,p 0xa94a48a52069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t3474_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,5,4,2,0] [] [] t3474 = true := by
  decide +kernel
def t3473 : CertTree := (.advance 7 9 t10886)
theorem t3473_ok : checkTreeNode 11 72 6 [1,0,0,0,5,3,0,4,2,0] [] [] t3473 = true := by
  dsimp only [t3473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10886_ok]
  decide +kernel
def t3472 : CertTree := (.advance 7 9 t10885)
theorem t3472_ok : checkTreeNode 11 72 6 [1,0,0,5,0,3,0,4,2,0] [] [] t3472 = true := by
  dsimp only [t3472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10885_ok]
  decide +kernel
def t3471 : CertTree := (.advance 7 9 t10884)
theorem t3471_ok : checkTreeNode 11 72 6 [1,0,5,0,0,3,0,4,2,0] [] [] t3471 = true := by
  dsimp only [t3471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10884_ok]
  decide +kernel
def t3470 : CertTree := (.conflictDup 0 2 7 9)
theorem t3470_ok : checkTreeNode 11 72 6 [1,5,0,0,0,3,0,4,2,0] [] [] t3470 = true := by
  decide +kernel
def t3469 : CertTree := (.dual 30 [(1,p 0x54a524529054a39889e6962882),(2,p 0x54a524529054839879a5922082),(2,p 0x54a52452903c739869638e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t3469_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,4,2,0] [5] [] t3469 = true := by
  decide +kernel
def t766 : CertTree := (.dual 30 [(1,p 0xa94a49529072a89e6962882),(2,p 0xa94a49529072279a5922082),(2,p 0x2a529229081e69638e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t766_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,3,0,2,0] [4] [] t766 = true := by
  decide +kernel
def t764 : CertTree := (.branch false t3469 [(1,t3470),(2,t3471),(3,t3472),(4,t3473),(6,t3474),(9,t3475)])
theorem t764_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,0,4,2,0] [] [] t764 = true := by
  dsimp only [t764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3469_ok,t3470_ok,t3471_ok,t3472_ok,t3473_ok,t3474_ok,t3475_ok]
  decide +kernel
end Pure11L72
