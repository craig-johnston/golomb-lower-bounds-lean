import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226852 : CertTree := (.conflictDup 2 5 5 9)
theorem t226852_ok : checkTreeNode 11 72 16 [1,3,15,10,7,12,9,5,6,2] [] [] t226852 = true := by
  decide +kernel
def t226851 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t226851_ok : checkTreeNode 11 72 16 [1,3,0,10,7,12,9,5,6,2] [15] [] t226851 = true := by
  decide +kernel
def t226850 : CertTree := (.conflictDup 1 4 6 10)
theorem t226850_ok : checkTreeNode 11 72 16 [1,3,15,7,9,10,12,5,6,2] [14] [] t226850 = true := by
  decide +kernel
def t226849 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226849_ok : checkTreeNode 11 72 16 [1,3,0,7,9,10,12,5,6,2] [15,14] [] t226849 = true := by
  decide +kernel
def t222606 : CertTree := (.conflictDup 0 4 6 9)
theorem t222606_ok : checkTreeNode 11 72 15 [1,3,12,9,10,7,14,5,6,2] [] [] t222606 = true := by
  decide +kernel
def t222605 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222605_ok : checkTreeNode 11 72 15 [1,3,12,9,10,7,0,5,6,2] [14] [] t222605 = true := by
  decide +kernel
def t222604 : CertTree := (.branch false t226851 [(2,t226852)])
theorem t222604_ok : checkTreeNode 11 72 15 [1,3,0,10,7,12,9,5,6,2] [] [] t222604 = true := by
  dsimp only [t222604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226851_ok,t226852_ok]
  decide +kernel
def t222603 : CertTree := (.conflictDup 2 4 6 10)
theorem t222603_ok : checkTreeNode 11 72 15 [1,3,14,9,7,12,10,5,6,2] [] [] t222603 = true := by
  decide +kernel
def t222602 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222602_ok : checkTreeNode 11 72 15 [1,3,0,9,7,12,10,5,6,2] [14] [] t222602 = true := by
  decide +kernel
def t222601 : CertTree := (.conflictDup 0 4 6 10)
theorem t222601_ok : checkTreeNode 11 72 15 [1,3,14,7,9,10,12,5,6,2] [] [] t222601 = true := by
  decide +kernel
def t222600 : CertTree := (.branch false t226849 [(2,t226850)])
theorem t222600_ok : checkTreeNode 11 72 15 [1,3,0,7,9,10,12,5,6,2] [14] [] t222600 = true := by
  dsimp only [t222600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226849_ok,t226850_ok]
  decide +kernel
def t212698 : CertTree := (.branch false t222605 [(6,t222606)])
theorem t212698_ok : checkTreeNode 11 72 14 [1,3,12,9,10,7,0,5,6,2] [] [] t212698 = true := by
  dsimp only [t212698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222605_ok,t222606_ok]
  decide +kernel
def t212697 : CertTree := (.advance 6 8 t222604)
theorem t212697_ok : checkTreeNode 11 72 14 [1,3,0,10,7,12,9,5,6,2] [] [] t212697 = true := by
  dsimp only [t212697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222604_ok]
  decide +kernel
def t212696 : CertTree := (.branch false t222602 [(2,t222603)])
theorem t212696_ok : checkTreeNode 11 72 14 [1,3,0,9,7,12,10,5,6,2] [] [] t212696 = true := by
  dsimp only [t212696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222602_ok,t222603_ok]
  decide +kernel
def t212695 : CertTree := (.branch false t222600 [(2,t222601)])
theorem t212695_ok : checkTreeNode 11 72 14 [1,3,0,7,9,10,12,5,6,2] [] [] t212695 = true := by
  dsimp only [t212695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222600_ok,t222601_ok]
  decide +kernel
def t212694 : CertTree := (.conflictDup 3 5 5 8)
theorem t212694_ok : checkTreeNode 11 72 14 [1,3,0,8,13,10,6,5,7,2] [] [] t212694 = true := by
  decide +kernel
def t212693 : CertTree := (.conflictDup 2 4 5 8)
theorem t212693_ok : checkTreeNode 11 72 14 [1,3,13,8,0,10,6,5,7,2] [] [] t212693 = true := by
  decide +kernel
def t212692 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t212692_ok : checkTreeNode 11 72 14 [1,3,0,8,0,10,6,5,7,2] [13] [] t212692 = true := by
  decide +kernel
def t193154 : CertTree := (.conflictDup 3 5 6 10)
theorem t193154_ok : checkTreeNode 11 72 13 [1,3,0,12,10,7,9,5,6,2] [] [] t193154 = true := by
  decide +kernel
def t193153 : CertTree := (.conflictDup 0 3 5 7)
theorem t193153_ok : checkTreeNode 11 72 13 [1,3,12,0,10,7,9,5,6,2] [] [] t193153 = true := by
  decide +kernel
def t193152 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t193152_ok : checkTreeNode 11 72 13 [1,3,0,0,10,7,9,5,6,2] [12] [] t193152 = true := by
  decide +kernel
def t193151 : CertTree := (.conflictDup 3 5 6 10)
theorem t193151_ok : checkTreeNode 11 72 13 [1,3,0,10,12,7,9,5,6,2] [] [] t193151 = true := by
  decide +kernel
def t193150 : CertTree := (.conflictDup 2 4 6 10)
theorem t193150_ok : checkTreeNode 11 72 13 [1,3,12,10,0,7,9,5,6,2] [] [] t193150 = true := by
  decide +kernel
def t193149 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t193149_ok : checkTreeNode 11 72 13 [1,3,0,10,0,7,9,5,6,2] [12] [] t193149 = true := by
  decide +kernel
def t193148 : CertTree := (.conflictDup 3 5 6 9)
theorem t193148_ok : checkTreeNode 11 72 13 [1,3,0,12,9,7,10,5,6,2] [] [] t193148 = true := by
  decide +kernel
def t193147 : CertTree := (.conflictDup 1 3 6 8)
theorem t193147_ok : checkTreeNode 11 72 13 [1,3,12,0,9,7,10,5,6,2] [] [] t193147 = true := by
  decide +kernel
def t193146 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t193146_ok : checkTreeNode 11 72 13 [1,3,0,0,9,7,10,5,6,2] [12] [] t193146 = true := by
  decide +kernel
def t193145 : CertTree := (.conflictDup 3 5 5 7)
theorem t193145_ok : checkTreeNode 11 72 13 [1,3,0,10,9,7,12,5,6,2] [] [] t193145 = true := by
  decide +kernel
def t193144 : CertTree := (.conflictDup 0 3 4 6)
theorem t193144_ok : checkTreeNode 11 72 13 [1,3,12,10,9,7,0,5,6,2] [] [] t193144 = true := by
  decide +kernel
def t193143 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193143_ok : checkTreeNode 11 72 13 [1,3,0,10,9,7,0,5,6,2] [12] [] t193143 = true := by
  decide +kernel
def t193142 : CertTree := (.conflictDup 3 5 6 9)
theorem t193142_ok : checkTreeNode 11 72 13 [1,3,0,9,12,7,10,5,6,2] [] [] t193142 = true := by
  decide +kernel
def t193141 : CertTree := (.conflictDup 2 4 6 9)
theorem t193141_ok : checkTreeNode 11 72 13 [1,3,12,9,0,7,10,5,6,2] [] [] t193141 = true := by
  decide +kernel
def t193140 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t193140_ok : checkTreeNode 11 72 13 [1,3,0,9,0,7,10,5,6,2] [12] [] t193140 = true := by
  decide +kernel
def t193139 : CertTree := (.conflictDup 4 6 6 8)
theorem t193139_ok : checkTreeNode 11 72 13 [1,3,0,9,10,7,12,5,6,2] [] [] t193139 = true := by
  decide +kernel
def t193138 : CertTree := (.advance 7 10 t212698)
theorem t193138_ok : checkTreeNode 11 72 13 [1,3,12,9,10,7,0,5,6,2] [] [] t193138 = true := by
  dsimp only [t193138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212698_ok]
  decide +kernel
def t193137 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193137_ok : checkTreeNode 11 72 13 [1,3,0,9,10,7,0,5,6,2] [12] [] t193137 = true := by
  decide +kernel
def t193136 : CertTree := (.conflictDup 3 5 5 7)
theorem t193136_ok : checkTreeNode 11 72 13 [1,3,0,12,7,10,9,5,6,2] [] [] t193136 = true := by
  decide +kernel
def t193135 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t193135_ok : checkTreeNode 11 72 13 [1,3,12,0,7,10,9,5,6,2] [] [] t193135 = true := by
  decide +kernel
def t193134 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t193134_ok : checkTreeNode 11 72 13 [1,3,0,0,7,10,9,5,6,2] [12] [] t193134 = true := by
  decide +kernel
def t193133 : CertTree := (.advance 7 10 t212697)
theorem t193133_ok : checkTreeNode 11 72 13 [1,3,0,10,7,12,9,5,6,2] [] [] t193133 = true := by
  dsimp only [t193133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212697_ok]
  decide +kernel
def t193132 : CertTree := (.conflictDup 2 4 6 10)
theorem t193132_ok : checkTreeNode 11 72 13 [1,3,12,10,7,0,9,5,6,2] [] [] t193132 = true := by
  decide +kernel
def t193131 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t193131_ok : checkTreeNode 11 72 13 [1,3,0,10,7,0,9,5,6,2] [12] [] t193131 = true := by
  decide +kernel
def t193130 : CertTree := (.conflictDup 3 5 5 7)
theorem t193130_ok : checkTreeNode 11 72 13 [1,3,0,12,7,9,10,5,6,2] [] [] t193130 = true := by
  decide +kernel
def t193129 : CertTree := (.conflictDup 1 3 6 8)
theorem t193129_ok : checkTreeNode 11 72 13 [1,3,12,0,7,9,10,5,6,2] [] [] t193129 = true := by
  decide +kernel
def t193128 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t193128_ok : checkTreeNode 11 72 13 [1,3,0,0,7,9,10,5,6,2] [12] [] t193128 = true := by
  decide +kernel
def t193127 : CertTree := (.conflictDup 3 5 6 8)
theorem t193127_ok : checkTreeNode 11 72 13 [1,3,0,10,7,9,12,5,6,2] [] [] t193127 = true := by
  decide +kernel
def t193126 : CertTree := (.conflictDup 0 3 4 6)
theorem t193126_ok : checkTreeNode 11 72 13 [1,3,12,10,7,9,0,5,6,2] [] [] t193126 = true := by
  decide +kernel
def t193125 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193125_ok : checkTreeNode 11 72 13 [1,3,0,10,7,9,0,5,6,2] [12] [] t193125 = true := by
  decide +kernel
def t193124 : CertTree := (.advance 7 10 t212696)
theorem t193124_ok : checkTreeNode 11 72 13 [1,3,0,9,7,12,10,5,6,2] [] [] t193124 = true := by
  dsimp only [t193124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212696_ok]
  decide +kernel
def t193123 : CertTree := (.conflictDup 2 4 6 9)
theorem t193123_ok : checkTreeNode 11 72 13 [1,3,12,9,7,0,10,5,6,2] [] [] t193123 = true := by
  decide +kernel
def t193122 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t193122_ok : checkTreeNode 11 72 13 [1,3,0,9,7,0,10,5,6,2] [12] [] t193122 = true := by
  decide +kernel
def t193121 : CertTree := (.conflictDup 4 6 6 8)
theorem t193121_ok : checkTreeNode 11 72 13 [1,3,0,9,7,10,12,5,6,2] [] [] t193121 = true := by
  decide +kernel
def t193120 : CertTree := (.conflictDup 0 3 3 5)
theorem t193120_ok : checkTreeNode 11 72 13 [1,3,12,9,7,10,0,5,6,2] [] [] t193120 = true := by
  decide +kernel
def t193119 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193119_ok : checkTreeNode 11 72 13 [1,3,0,9,7,10,0,5,6,2] [12] [] t193119 = true := by
  decide +kernel
def t193118 : CertTree := (.conflictDup 4 6 6 10)
theorem t193118_ok : checkTreeNode 11 72 13 [1,3,0,7,12,10,9,5,6,2] [] [] t193118 = true := by
  decide +kernel
def t193117 : CertTree := (.conflictDup 1 4 6 10)
theorem t193117_ok : checkTreeNode 11 72 13 [1,3,12,7,0,10,9,5,6,2] [] [] t193117 = true := by
  decide +kernel
def t193116 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t193116_ok : checkTreeNode 11 72 13 [1,3,0,7,0,10,9,5,6,2] [12] [] t193116 = true := by
  decide +kernel
def t193115 : CertTree := (.conflictDup 4 6 6 10)
theorem t193115_ok : checkTreeNode 11 72 13 [1,3,0,7,10,12,9,5,6,2] [] [] t193115 = true := by
  decide +kernel
def t193114 : CertTree := (.conflictDup 1 4 6 10)
theorem t193114_ok : checkTreeNode 11 72 13 [1,3,12,7,10,0,9,5,6,2] [] [] t193114 = true := by
  decide +kernel
def t193113 : CertTree := (.dual 4 [(1,p 0x18c61220c4),(3,p 0x318c)] [])
theorem t193113_ok : checkTreeNode 11 72 13 [1,3,0,7,10,0,9,5,6,2] [12] [] t193113 = true := by
  decide +kernel
def t193112 : CertTree := (.conflictDup 4 6 6 9)
theorem t193112_ok : checkTreeNode 11 72 13 [1,3,0,7,12,9,10,5,6,2] [] [] t193112 = true := by
  decide +kernel
def t193111 : CertTree := (.conflictDup 0 4 6 10)
theorem t193111_ok : checkTreeNode 11 72 13 [1,3,12,7,0,9,10,5,6,2] [] [] t193111 = true := by
  decide +kernel
def t193110 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t193110_ok : checkTreeNode 11 72 13 [1,3,0,7,0,9,10,5,6,2] [12] [] t193110 = true := by
  decide +kernel
def t193109 : CertTree := (.conflictDup 3 5 6 8)
theorem t193109_ok : checkTreeNode 11 72 13 [1,3,0,7,10,9,12,5,6,2] [] [] t193109 = true := by
  decide +kernel
def t193108 : CertTree := (.conflictDup 2 4 4 6)
theorem t193108_ok : checkTreeNode 11 72 13 [1,3,12,7,10,9,0,5,6,2] [] [] t193108 = true := by
  decide +kernel
def t193107 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193107_ok : checkTreeNode 11 72 13 [1,3,0,7,10,9,0,5,6,2] [12] [] t193107 = true := by
  decide +kernel
def t193106 : CertTree := (.conflictDup 4 6 6 9)
theorem t193106_ok : checkTreeNode 11 72 13 [1,3,0,7,9,12,10,5,6,2] [] [] t193106 = true := by
  decide +kernel
def t193105 : CertTree := (.conflictDup 0 4 6 10)
theorem t193105_ok : checkTreeNode 11 72 13 [1,3,12,7,9,0,10,5,6,2] [] [] t193105 = true := by
  decide +kernel
def t193104 : CertTree := (.dual 10000 [(3333,p 0x318c1c318818c2),(6667,p 0x318c)] [])
theorem t193104_ok : checkTreeNode 11 72 13 [1,3,0,7,9,0,10,5,6,2] [12] [] t193104 = true := by
  decide +kernel
def t193103 : CertTree := (.advance 7 10 t212695)
theorem t193103_ok : checkTreeNode 11 72 13 [1,3,0,7,9,10,12,5,6,2] [] [] t193103 = true := by
  dsimp only [t193103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212695_ok]
  decide +kernel
def t193102 : CertTree := (.conflictDup 2 4 4 6)
theorem t193102_ok : checkTreeNode 11 72 13 [1,3,12,7,9,10,0,5,6,2] [] [] t193102 = true := by
  decide +kernel
def t193101 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t193101_ok : checkTreeNode 11 72 13 [1,3,0,7,9,10,0,5,6,2] [12] [] t193101 = true := by
  decide +kernel
def t193100 : CertTree := (.branch false t212692 [(2,t212693),(4,t212694)])
theorem t193100_ok : checkTreeNode 11 72 13 [1,3,0,8,0,10,6,5,7,2] [] [] t193100 = true := by
  dsimp only [t193100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212692_ok,t212693_ok,t212694_ok]
  decide +kernel
def t193099 : CertTree := (.conflictDup 4 6 6 9)
theorem t193099_ok : checkTreeNode 11 72 13 [1,3,0,9,7,12,6,5,8,2] [] [] t193099 = true := by
  decide +kernel
def t193098 : CertTree := (.conflictDup 1 3 7 10)
theorem t193098_ok : checkTreeNode 11 72 13 [1,3,12,9,7,0,6,5,8,2] [] [] t193098 = true := by
  decide +kernel
def t193097 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t193097_ok : checkTreeNode 11 72 13 [1,3,0,9,7,0,6,5,8,2] [12] [] t193097 = true := by
  decide +kernel
def t193096 : CertTree := (.conflictDup 4 6 6 10)
theorem t193096_ok : checkTreeNode 11 72 13 [1,3,0,7,9,12,6,5,8,2] [] [] t193096 = true := by
  decide +kernel
def t193095 : CertTree := (.conflictDup 1 3 7 10)
theorem t193095_ok : checkTreeNode 11 72 13 [1,3,12,7,9,0,6,5,8,2] [] [] t193095 = true := by
  decide +kernel
def t193094 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t193094_ok : checkTreeNode 11 72 13 [1,3,0,7,9,0,6,5,8,2] [12] [] t193094 = true := by
  decide +kernel
def t164067 : CertTree := (.branch false t193152 [(2,t193153),(3,t193154)])
theorem t164067_ok : checkTreeNode 11 72 12 [1,3,0,0,10,7,9,5,6,2] [] [] t164067 = true := by
  dsimp only [t164067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193152_ok,t193153_ok,t193154_ok]
  decide +kernel
def t164066 : CertTree := (.branch false t193149 [(2,t193150),(4,t193151)])
theorem t164066_ok : checkTreeNode 11 72 12 [1,3,0,10,0,7,9,5,6,2] [] [] t164066 = true := by
  dsimp only [t164066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193149_ok,t193150_ok,t193151_ok]
  decide +kernel
def t164065 : CertTree := (.branch false t193146 [(2,t193147),(3,t193148)])
theorem t164065_ok : checkTreeNode 11 72 12 [1,3,0,0,9,7,10,5,6,2] [] [] t164065 = true := by
  dsimp only [t164065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193146_ok,t193147_ok,t193148_ok]
  decide +kernel
def t164064 : CertTree := (.branch false t193143 [(2,t193144),(6,t193145)])
theorem t164064_ok : checkTreeNode 11 72 12 [1,3,0,10,9,7,0,5,6,2] [] [] t164064 = true := by
  dsimp only [t164064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193143_ok,t193144_ok,t193145_ok]
  decide +kernel
def t164063 : CertTree := (.branch false t193140 [(2,t193141),(4,t193142)])
theorem t164063_ok : checkTreeNode 11 72 12 [1,3,0,9,0,7,10,5,6,2] [] [] t164063 = true := by
  dsimp only [t164063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193140_ok,t193141_ok,t193142_ok]
  decide +kernel
def t164062 : CertTree := (.branch false t193137 [(2,t193138),(6,t193139)])
theorem t164062_ok : checkTreeNode 11 72 12 [1,3,0,9,10,7,0,5,6,2] [] [] t164062 = true := by
  dsimp only [t164062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193137_ok,t193138_ok,t193139_ok]
  decide +kernel
def t164061 : CertTree := (.branch false t193134 [(2,t193135),(3,t193136)])
theorem t164061_ok : checkTreeNode 11 72 12 [1,3,0,0,7,10,9,5,6,2] [] [] t164061 = true := by
  dsimp only [t164061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193134_ok,t193135_ok,t193136_ok]
  decide +kernel
def t164060 : CertTree := (.branch false t193131 [(2,t193132),(5,t193133)])
theorem t164060_ok : checkTreeNode 11 72 12 [1,3,0,10,7,0,9,5,6,2] [] [] t164060 = true := by
  dsimp only [t164060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193131_ok,t193132_ok,t193133_ok]
  decide +kernel
def t164059 : CertTree := (.branch false t193128 [(2,t193129),(3,t193130)])
theorem t164059_ok : checkTreeNode 11 72 12 [1,3,0,0,7,9,10,5,6,2] [] [] t164059 = true := by
  dsimp only [t164059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193128_ok,t193129_ok,t193130_ok]
  decide +kernel
def t164058 : CertTree := (.branch false t193125 [(2,t193126),(6,t193127)])
theorem t164058_ok : checkTreeNode 11 72 12 [1,3,0,10,7,9,0,5,6,2] [] [] t164058 = true := by
  dsimp only [t164058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193125_ok,t193126_ok,t193127_ok]
  decide +kernel
def t164057 : CertTree := (.branch false t193122 [(2,t193123),(5,t193124)])
theorem t164057_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,10,5,6,2] [] [] t164057 = true := by
  dsimp only [t164057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193122_ok,t193123_ok,t193124_ok]
  decide +kernel
def t164056 : CertTree := (.branch false t193119 [(2,t193120),(6,t193121)])
theorem t164056_ok : checkTreeNode 11 72 12 [1,3,0,9,7,10,0,5,6,2] [] [] t164056 = true := by
  dsimp only [t164056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193119_ok,t193120_ok,t193121_ok]
  decide +kernel
def t164055 : CertTree := (.branch false t193116 [(2,t193117),(4,t193118)])
theorem t164055_ok : checkTreeNode 11 72 12 [1,3,0,7,0,10,9,5,6,2] [] [] t164055 = true := by
  dsimp only [t164055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193116_ok,t193117_ok,t193118_ok]
  decide +kernel
def t164054 : CertTree := (.branch false t193113 [(2,t193114),(5,t193115)])
theorem t164054_ok : checkTreeNode 11 72 12 [1,3,0,7,10,0,9,5,6,2] [] [] t164054 = true := by
  dsimp only [t164054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193113_ok,t193114_ok,t193115_ok]
  decide +kernel
def t164053 : CertTree := (.branch false t193110 [(2,t193111),(4,t193112)])
theorem t164053_ok : checkTreeNode 11 72 12 [1,3,0,7,0,9,10,5,6,2] [] [] t164053 = true := by
  dsimp only [t164053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193110_ok,t193111_ok,t193112_ok]
  decide +kernel
def t164052 : CertTree := (.branch false t193107 [(2,t193108),(6,t193109)])
theorem t164052_ok : checkTreeNode 11 72 12 [1,3,0,7,10,9,0,5,6,2] [] [] t164052 = true := by
  dsimp only [t164052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193107_ok,t193108_ok,t193109_ok]
  decide +kernel
def t164051 : CertTree := (.branch false t193104 [(2,t193105),(5,t193106)])
theorem t164051_ok : checkTreeNode 11 72 12 [1,3,0,7,9,0,10,5,6,2] [] [] t164051 = true := by
  dsimp only [t164051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193104_ok,t193105_ok,t193106_ok]
  decide +kernel
def t164050 : CertTree := (.branch false t193101 [(2,t193102),(6,t193103)])
theorem t164050_ok : checkTreeNode 11 72 12 [1,3,0,7,9,10,0,5,6,2] [] [] t164050 = true := by
  dsimp only [t164050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193101_ok,t193102_ok,t193103_ok]
  decide +kernel
def t164049 : CertTree := (.advance 7 9 t193100)
theorem t164049_ok : checkTreeNode 11 72 12 [1,3,0,8,0,10,6,5,7,2] [] [] t164049 = true := by
  dsimp only [t164049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193100_ok]
  decide +kernel
def t164048 : CertTree := (.branch false t193097 [(2,t193098),(5,t193099)])
theorem t164048_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,6,5,8,2] [] [] t164048 = true := by
  dsimp only [t164048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193097_ok,t193098_ok,t193099_ok]
  decide +kernel
def t164047 : CertTree := (.branch false t193094 [(2,t193095),(5,t193096)])
theorem t164047_ok : checkTreeNode 11 72 12 [1,3,0,7,9,0,6,5,8,2] [] [] t164047 = true := by
  dsimp only [t164047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193094_ok,t193095_ok,t193096_ok]
  decide +kernel
def t127642 : CertTree := (.advance 7 9 t164067)
theorem t127642_ok : checkTreeNode 11 72 11 [1,3,0,0,10,7,9,5,6,2] [] [] t127642 = true := by
  dsimp only [t127642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164067_ok]
  decide +kernel
def t127641 : CertTree := (.advance 7 9 t164066)
theorem t127641_ok : checkTreeNode 11 72 11 [1,3,0,10,0,7,9,5,6,2] [] [] t127641 = true := by
  dsimp only [t127641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164066_ok]
  decide +kernel
def t127640 : CertTree := (.conflictDup 1 3 7 10)
theorem t127640_ok : checkTreeNode 11 72 11 [1,3,10,0,0,7,9,5,6,2] [] [] t127640 = true := by
  decide +kernel
def t127639 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t127639_ok : checkTreeNode 11 72 11 [1,3,0,0,0,7,9,5,6,2] [10] [] t127639 = true := by
  decide +kernel
def t127638 : CertTree := (.advance 7 9 t164065)
theorem t127638_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,10,5,6,2] [] [] t127638 = true := by
  dsimp only [t127638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164065_ok]
  decide +kernel
def t127637 : CertTree := (.advance 7 9 t164064)
theorem t127637_ok : checkTreeNode 11 72 11 [1,3,0,10,9,7,0,5,6,2] [] [] t127637 = true := by
  dsimp only [t127637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164064_ok]
  decide +kernel
def t127636 : CertTree := (.conflictDup 1 3 7 10)
theorem t127636_ok : checkTreeNode 11 72 11 [1,3,10,0,9,7,0,5,6,2] [] [] t127636 = true := by
  decide +kernel
def t127635 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t127635_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,0,5,6,2] [10] [] t127635 = true := by
  decide +kernel
def t127634 : CertTree := (.advance 7 9 t164063)
theorem t127634_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,10,5,6,2] [] [] t127634 = true := by
  dsimp only [t127634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164063_ok]
  decide +kernel
def t127633 : CertTree := (.advance 7 9 t164062)
theorem t127633_ok : checkTreeNode 11 72 11 [1,3,0,9,10,7,0,5,6,2] [] [] t127633 = true := by
  dsimp only [t127633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164062_ok]
  decide +kernel
def t127632 : CertTree := (.conflictDup 1 3 7 10)
theorem t127632_ok : checkTreeNode 11 72 11 [1,3,10,9,0,7,0,5,6,2] [] [] t127632 = true := by
  decide +kernel
def t127631 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t127631_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,0,5,6,2] [10] [] t127631 = true := by
  decide +kernel
def t127630 : CertTree := (.advance 7 9 t164061)
theorem t127630_ok : checkTreeNode 11 72 11 [1,3,0,0,7,10,9,5,6,2] [] [] t127630 = true := by
  dsimp only [t127630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164061_ok]
  decide +kernel
def t127629 : CertTree := (.advance 7 9 t164060)
theorem t127629_ok : checkTreeNode 11 72 11 [1,3,0,10,7,0,9,5,6,2] [] [] t127629 = true := by
  dsimp only [t127629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164060_ok]
  decide +kernel
def t127628 : CertTree := (.conflictDup 1 3 7 10)
theorem t127628_ok : checkTreeNode 11 72 11 [1,3,10,0,7,0,9,5,6,2] [] [] t127628 = true := by
  decide +kernel
def t127627 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127627_ok : checkTreeNode 11 72 11 [1,3,0,0,7,0,9,5,6,2] [10] [] t127627 = true := by
  decide +kernel
def t127626 : CertTree := (.advance 7 9 t164059)
theorem t127626_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,10,5,6,2] [] [] t127626 = true := by
  dsimp only [t127626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164059_ok]
  decide +kernel
def t127625 : CertTree := (.advance 7 9 t164058)
theorem t127625_ok : checkTreeNode 11 72 11 [1,3,0,10,7,9,0,5,6,2] [] [] t127625 = true := by
  dsimp only [t127625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164058_ok]
  decide +kernel
def t127624 : CertTree := (.conflictDup 1 3 7 10)
theorem t127624_ok : checkTreeNode 11 72 11 [1,3,10,0,7,9,0,5,6,2] [] [] t127624 = true := by
  decide +kernel
def t127623 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t127623_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,0,5,6,2] [10] [] t127623 = true := by
  decide +kernel
def t127622 : CertTree := (.advance 7 9 t164057)
theorem t127622_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,10,5,6,2] [] [] t127622 = true := by
  dsimp only [t127622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164057_ok]
  decide +kernel
def t127621 : CertTree := (.advance 7 9 t164056)
theorem t127621_ok : checkTreeNode 11 72 11 [1,3,0,9,7,10,0,5,6,2] [] [] t127621 = true := by
  dsimp only [t127621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164056_ok]
  decide +kernel
def t127620 : CertTree := (.conflictDup 1 3 7 10)
theorem t127620_ok : checkTreeNode 11 72 11 [1,3,10,9,7,0,0,5,6,2] [] [] t127620 = true := by
  decide +kernel
def t127619 : CertTree := (.dual 4 [(1,p 0x22318c24318818c2),(2,p 0x1e318c)] [])
theorem t127619_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,0,5,6,2] [10] [] t127619 = true := by
  decide +kernel
def t127618 : CertTree := (.advance 7 9 t164055)
theorem t127618_ok : checkTreeNode 11 72 11 [1,3,0,7,0,10,9,5,6,2] [] [] t127618 = true := by
  dsimp only [t127618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164055_ok]
  decide +kernel
def t127617 : CertTree := (.advance 7 9 t164054)
theorem t127617_ok : checkTreeNode 11 72 11 [1,3,0,7,10,0,9,5,6,2] [] [] t127617 = true := by
  dsimp only [t127617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164054_ok]
  decide +kernel
def t127616 : CertTree := (.conflictDup 1 3 7 10)
theorem t127616_ok : checkTreeNode 11 72 11 [1,3,10,7,0,0,9,5,6,2] [] [] t127616 = true := by
  decide +kernel
def t127615 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127615_ok : checkTreeNode 11 72 11 [1,3,0,7,0,0,9,5,6,2] [10] [] t127615 = true := by
  decide +kernel
def t127614 : CertTree := (.advance 7 9 t164053)
theorem t127614_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,10,5,6,2] [] [] t127614 = true := by
  dsimp only [t127614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164053_ok]
  decide +kernel
def t127613 : CertTree := (.advance 7 9 t164052)
theorem t127613_ok : checkTreeNode 11 72 11 [1,3,0,7,10,9,0,5,6,2] [] [] t127613 = true := by
  dsimp only [t127613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164052_ok]
  decide +kernel
def t127612 : CertTree := (.conflictDup 1 3 7 10)
theorem t127612_ok : checkTreeNode 11 72 11 [1,3,10,7,0,9,0,5,6,2] [] [] t127612 = true := by
  decide +kernel
def t127611 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t127611_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,0,5,6,2] [10] [] t127611 = true := by
  decide +kernel
def t127610 : CertTree := (.advance 7 9 t164051)
theorem t127610_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,10,5,6,2] [] [] t127610 = true := by
  dsimp only [t127610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164051_ok]
  decide +kernel
def t127609 : CertTree := (.advance 7 9 t164050)
theorem t127609_ok : checkTreeNode 11 72 11 [1,3,0,7,9,10,0,5,6,2] [] [] t127609 = true := by
  dsimp only [t127609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164050_ok]
  decide +kernel
def t127608 : CertTree := (.conflictDup 1 3 7 10)
theorem t127608_ok : checkTreeNode 11 72 11 [1,3,10,7,9,0,0,5,6,2] [] [] t127608 = true := by
  decide +kernel
def t127607 : CertTree := (.dual 4 [(1,p 0x22318c24318818c2),(2,p 0x1e318c)] [])
theorem t127607_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,0,5,6,2] [10] [] t127607 = true := by
  decide +kernel
def t127606 : CertTree := (.conflictDup 4 6 6 9)
theorem t127606_ok : checkTreeNode 11 72 11 [1,3,0,0,8,10,6,5,7,2] [] [] t127606 = true := by
  decide +kernel
def t127605 : CertTree := (.conflictDup 3 5 6 9)
theorem t127605_ok : checkTreeNode 11 72 11 [1,3,0,10,8,0,6,5,7,2] [] [] t127605 = true := by
  decide +kernel
def t127604 : CertTree := (.conflictDup 0 3 7 10)
theorem t127604_ok : checkTreeNode 11 72 11 [1,3,10,0,8,0,6,5,7,2] [] [] t127604 = true := by
  decide +kernel
def t127603 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t127603_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,6,5,7,2] [10] [] t127603 = true := by
  decide +kernel
def t127602 : CertTree := (.advance 6 8 t164049)
theorem t127602_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,6,5,7,2] [] [] t127602 = true := by
  dsimp only [t127602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164049_ok]
  decide +kernel
def t127601 : CertTree := (.conflictDup 3 5 6 9)
theorem t127601_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,6,5,7,2] [] [] t127601 = true := by
  decide +kernel
def t127600 : CertTree := (.conflictDup 0 3 7 10)
theorem t127600_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,6,5,7,2] [] [] t127600 = true := by
  decide +kernel
def t127599 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t127599_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,6,5,7,2] [10] [] t127599 = true := by
  decide +kernel
def t127598 : CertTree := (.conflictDup 3 5 7 10)
theorem t127598_ok : checkTreeNode 11 72 11 [1,3,0,9,8,7,6,5,10,2] [] [] t127598 = true := by
  decide +kernel
def t127597 : CertTree := (.conflictDup 1 3 5 7)
theorem t127597_ok : checkTreeNode 11 72 11 [1,3,10,9,8,7,6,5,0,2] [] [] t127597 = true := by
  decide +kernel
def t127596 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127596_ok : checkTreeNode 11 72 11 [1,3,0,9,8,7,6,5,0,2] [10] [] t127596 = true := by
  decide +kernel
def t127595 : CertTree := (.conflictDup 3 5 7 10)
theorem t127595_ok : checkTreeNode 11 72 11 [1,3,0,8,9,7,6,5,10,2] [] [] t127595 = true := by
  decide +kernel
def t127594 : CertTree := (.conflictDup 2 4 5 8)
theorem t127594_ok : checkTreeNode 11 72 11 [1,3,10,8,9,7,6,5,0,2] [] [] t127594 = true := by
  decide +kernel
def t127593 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127593_ok : checkTreeNode 11 72 11 [1,3,0,8,9,7,6,5,0,2] [10] [] t127593 = true := by
  decide +kernel
def t127592 : CertTree := (.advance 6 8 t164048)
theorem t127592_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,6,5,8,2] [] [] t127592 = true := by
  dsimp only [t127592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164048_ok]
  decide +kernel
def t127591 : CertTree := (.conflictDup 4 6 7 9)
theorem t127591_ok : checkTreeNode 11 72 11 [1,3,0,9,7,8,6,5,10,2] [] [] t127591 = true := by
  decide +kernel
def t127590 : CertTree := (.conflictDup 2 4 5 8)
theorem t127590_ok : checkTreeNode 11 72 11 [1,3,10,9,7,8,6,5,0,2] [] [] t127590 = true := by
  decide +kernel
def t127589 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127589_ok : checkTreeNode 11 72 11 [1,3,0,9,7,8,6,5,0,2] [10] [] t127589 = true := by
  decide +kernel
def t127588 : CertTree := (.conflictDup 1 3 8 10)
theorem t127588_ok : checkTreeNode 11 72 11 [1,3,9,0,7,8,6,5,10,2] [] [] t127588 = true := by
  decide +kernel
def t127587 : CertTree := (.conflictDup 2 4 5 8)
theorem t127587_ok : checkTreeNode 11 72 11 [1,3,9,10,7,8,6,5,0,2] [] [] t127587 = true := by
  decide +kernel
def t127586 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t127586_ok : checkTreeNode 11 72 11 [1,3,9,0,7,8,6,5,0,2] [10] [] t127586 = true := by
  decide +kernel
def t127585 : CertTree := (.conflictDup 1 3 8 10)
theorem t127585_ok : checkTreeNode 11 72 11 [1,3,9,8,7,0,6,5,10,2] [] [] t127585 = true := by
  decide +kernel
def t127584 : CertTree := (.conflictDup 0 4 5 8)
theorem t127584_ok : checkTreeNode 11 72 11 [1,3,9,8,7,10,6,5,0,2] [] [] t127584 = true := by
  decide +kernel
def t127583 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t127583_ok : checkTreeNode 11 72 11 [1,3,9,8,7,0,6,5,0,2] [10] [] t127583 = true := by
  decide +kernel
def t127582 : CertTree := (.advance 6 8 t164047)
theorem t127582_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,6,5,8,2] [] [] t127582 = true := by
  dsimp only [t127582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164047_ok]
  decide +kernel
def t127581 : CertTree := (.conflictDup 4 6 7 10)
theorem t127581_ok : checkTreeNode 11 72 11 [1,3,0,7,9,8,6,5,10,2] [] [] t127581 = true := by
  decide +kernel
def t127580 : CertTree := (.conflictDup 0 3 5 7)
theorem t127580_ok : checkTreeNode 11 72 11 [1,3,10,7,9,8,6,5,0,2] [] [] t127580 = true := by
  decide +kernel
def t127579 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127579_ok : checkTreeNode 11 72 11 [1,3,0,7,9,8,6,5,0,2] [10] [] t127579 = true := by
  decide +kernel
def t127578 : CertTree := (.conflictDup 1 3 8 10)
theorem t127578_ok : checkTreeNode 11 72 11 [1,3,9,7,8,0,6,5,10,2] [] [] t127578 = true := by
  decide +kernel
def t127577 : CertTree := (.conflictDup 2 4 5 7)
theorem t127577_ok : checkTreeNode 11 72 11 [1,3,9,7,8,10,6,5,0,2] [] [] t127577 = true := by
  decide +kernel
def t127576 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t127576_ok : checkTreeNode 11 72 11 [1,3,9,7,8,0,6,5,0,2] [10] [] t127576 = true := by
  decide +kernel
def t88351 : CertTree := (.branch false t127639 [(2,t127640),(3,t127641),(4,t127642)])
theorem t88351_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,9,5,6,2] [] [] t88351 = true := by
  dsimp only [t88351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127639_ok,t127640_ok,t127641_ok,t127642_ok]
  decide +kernel
def t88350 : CertTree := (.branch false t127635 [(2,t127636),(3,t127637),(6,t127638)])
theorem t88350_ok : checkTreeNode 11 72 10 [1,3,0,0,9,7,0,5,6,2] [] [] t88350 = true := by
  dsimp only [t88350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127635_ok,t127636_ok,t127637_ok,t127638_ok]
  decide +kernel
def t88349 : CertTree := (.branch false t127631 [(2,t127632),(4,t127633),(6,t127634)])
theorem t88349_ok : checkTreeNode 11 72 10 [1,3,0,9,0,7,0,5,6,2] [] [] t88349 = true := by
  dsimp only [t88349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127631_ok,t127632_ok,t127633_ok,t127634_ok]
  decide +kernel
def t88348 : CertTree := (.conflictDup 0 3 7 10)
theorem t88348_ok : checkTreeNode 11 72 10 [1,3,9,0,0,7,0,5,6,2] [] [] t88348 = true := by
  decide +kernel
def t88347 : CertTree := (.dual 10000 [(1429,p 0x2239cc34b24318818c2),(1428,p 0x1e39cc3491c318818c2),(2857,p 0x1ce7162108)] [])
theorem t88347_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,0,5,6,2] [9] [] t88347 = true := by
  decide +kernel
def t88346 : CertTree := (.branch false t127627 [(2,t127628),(3,t127629),(5,t127630)])
theorem t88346_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,9,5,6,2] [] [] t88346 = true := by
  dsimp only [t88346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127627_ok,t127628_ok,t127629_ok,t127630_ok]
  decide +kernel
def t88345 : CertTree := (.branch false t127623 [(2,t127624),(3,t127625),(6,t127626)])
theorem t88345_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,0,5,6,2] [] [] t88345 = true := by
  dsimp only [t88345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127623_ok,t127624_ok,t127625_ok,t127626_ok]
  decide +kernel
def t88344 : CertTree := (.branch false t127619 [(2,t127620),(5,t127621),(6,t127622)])
theorem t88344_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,0,5,6,2] [] [] t88344 = true := by
  dsimp only [t88344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127619_ok,t127620_ok,t127621_ok,t127622_ok]
  decide +kernel
def t88343 : CertTree := (.conflictDup 0 3 7 10)
theorem t88343_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,0,5,6,2] [] [] t88343 = true := by
  decide +kernel
def t88342 : CertTree := (.dual 10001 [(1429,p 0x2678c628b24318818c2),(1428,p 0x1e68c628b1c318818c2),(2857,p 0x3c63182108)] [])
theorem t88342_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,0,5,6,2] [9] [] t88342 = true := by
  decide +kernel
def t88341 : CertTree := (.branch false t127615 [(2,t127616),(4,t127617),(5,t127618)])
theorem t88341_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,9,5,6,2] [] [] t88341 = true := by
  dsimp only [t88341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127615_ok,t127616_ok,t127617_ok,t127618_ok]
  decide +kernel
def t88340 : CertTree := (.branch false t127611 [(2,t127612),(4,t127613),(6,t127614)])
theorem t88340_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,0,5,6,2] [] [] t88340 = true := by
  dsimp only [t88340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127611_ok,t127612_ok,t127613_ok,t127614_ok]
  decide +kernel
def t88339 : CertTree := (.branch false t127607 [(2,t127608),(5,t127609),(6,t127610)])
theorem t88339_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,0,5,6,2] [] [] t88339 = true := by
  dsimp only [t88339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127607_ok,t127608_ok,t127609_ok,t127610_ok]
  decide +kernel
def t88338 : CertTree := (.conflictDup 0 3 7 10)
theorem t88338_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,0,5,6,2] [] [] t88338 = true := by
  decide +kernel
def t88337 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t88337_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,0,5,6,2] [9] [] t88337 = true := by
  decide +kernel
def t88336 : CertTree := (.branch false t127603 [(2,t127604),(3,t127605),(5,t127606)])
theorem t88336_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,6,5,7,2] [] [] t88336 = true := by
  dsimp only [t88336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127603_ok,t127604_ok,t127605_ok,t127606_ok]
  decide +kernel
def t88335 : CertTree := (.branch false t127599 [(2,t127600),(4,t127601),(5,t127602)])
theorem t88335_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,6,5,7,2] [] [] t88335 = true := by
  dsimp only [t88335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127599_ok,t127600_ok,t127601_ok,t127602_ok]
  decide +kernel
def t88334 : CertTree := (.conflictDup 6 8 8 10)
theorem t88334_ok : checkTreeNode 11 72 10 [1,3,0,0,8,7,6,5,9,2] [] [] t88334 = true := by
  decide +kernel
def t88333 : CertTree := (.branch false t127596 [(2,t127597),(8,t127598)])
theorem t88333_ok : checkTreeNode 11 72 10 [1,3,0,9,8,7,6,5,0,2] [] [] t88333 = true := by
  dsimp only [t88333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127596_ok,t127597_ok,t127598_ok]
  decide +kernel
def t88332 : CertTree := (.conflictDup 0 3 5 7)
theorem t88332_ok : checkTreeNode 11 72 10 [1,3,9,0,8,7,6,5,0,2] [] [] t88332 = true := by
  decide +kernel
def t88331 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88331_ok : checkTreeNode 11 72 10 [1,3,0,0,8,7,6,5,0,2] [9] [] t88331 = true := by
  decide +kernel
def t88330 : CertTree := (.conflictDup 6 8 8 10)
theorem t88330_ok : checkTreeNode 11 72 10 [1,3,0,8,0,7,6,5,9,2] [] [] t88330 = true := by
  decide +kernel
def t88329 : CertTree := (.branch false t127593 [(2,t127594),(8,t127595)])
theorem t88329_ok : checkTreeNode 11 72 10 [1,3,0,8,9,7,6,5,0,2] [] [] t88329 = true := by
  dsimp only [t88329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127593_ok,t127594_ok,t127595_ok]
  decide +kernel
def t88328 : CertTree := (.conflictDup 0 3 5 7)
theorem t88328_ok : checkTreeNode 11 72 10 [1,3,9,8,0,7,6,5,0,2] [] [] t88328 = true := by
  decide +kernel
def t88327 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t88327_ok : checkTreeNode 11 72 10 [1,3,0,8,0,7,6,5,0,2] [9] [] t88327 = true := by
  decide +kernel
def t88326 : CertTree := (.conflictDup 5 7 7 10)
theorem t88326_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,6,5,8,2] [] [] t88326 = true := by
  decide +kernel
def t88325 : CertTree := (.advance 8 10 t127592)
theorem t88325_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,6,5,8,2] [] [] t88325 = true := by
  dsimp only [t88325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127592_ok]
  decide +kernel
def t88324 : CertTree := (.conflictDup 0 3 7 9)
theorem t88324_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,6,5,8,2] [] [] t88324 = true := by
  decide +kernel
def t88323 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88323_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,6,5,8,2] [9] [] t88323 = true := by
  decide +kernel
def t88322 : CertTree := (.conflictDup 6 8 8 10)
theorem t88322_ok : checkTreeNode 11 72 10 [1,3,0,0,7,8,6,5,9,2] [] [] t88322 = true := by
  decide +kernel
def t88321 : CertTree := (.branch false t127589 [(2,t127590),(8,t127591)])
theorem t88321_ok : checkTreeNode 11 72 10 [1,3,0,9,7,8,6,5,0,2] [] [] t88321 = true := by
  dsimp only [t88321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127589_ok,t127590_ok,t127591_ok]
  decide +kernel
def t88320 : CertTree := (.branch false t127586 [(3,t127587),(8,t127588)])
theorem t88320_ok : checkTreeNode 11 72 10 [1,3,9,0,7,8,6,5,0,2] [] [] t88320 = true := by
  dsimp only [t88320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127586_ok,t127587_ok,t127588_ok]
  decide +kernel
def t88319 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88319_ok : checkTreeNode 11 72 10 [1,3,0,0,7,8,6,5,0,2] [9] [] t88319 = true := by
  decide +kernel
def t88318 : CertTree := (.conflictDup 6 8 8 10)
theorem t88318_ok : checkTreeNode 11 72 10 [1,3,0,8,7,0,6,5,9,2] [] [] t88318 = true := by
  decide +kernel
def t88317 : CertTree := (.conflictDup 3 5 5 7)
theorem t88317_ok : checkTreeNode 11 72 10 [1,3,0,8,7,9,6,5,0,2] [] [] t88317 = true := by
  decide +kernel
def t88316 : CertTree := (.branch false t127583 [(5,t127584),(8,t127585)])
theorem t88316_ok : checkTreeNode 11 72 10 [1,3,9,8,7,0,6,5,0,2] [] [] t88316 = true := by
  dsimp only [t88316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127583_ok,t127584_ok,t127585_ok]
  decide +kernel
def t88315 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t88315_ok : checkTreeNode 11 72 10 [1,3,0,8,7,0,6,5,0,2] [9] [] t88315 = true := by
  decide +kernel
def t88314 : CertTree := (.conflictDup 5 7 7 10)
theorem t88314_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,6,5,8,2] [] [] t88314 = true := by
  decide +kernel
def t88313 : CertTree := (.advance 8 10 t127582)
theorem t88313_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,6,5,8,2] [] [] t88313 = true := by
  dsimp only [t88313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127582_ok]
  decide +kernel
def t88312 : CertTree := (.conflictDup 0 3 7 9)
theorem t88312_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,6,5,8,2] [] [] t88312 = true := by
  decide +kernel
def t88311 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88311_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,6,5,8,2] [9] [] t88311 = true := by
  decide +kernel
def t88310 : CertTree := (.conflictDup 6 8 8 10)
theorem t88310_ok : checkTreeNode 11 72 10 [1,3,0,7,0,8,6,5,9,2] [] [] t88310 = true := by
  decide +kernel
def t88309 : CertTree := (.branch false t127579 [(2,t127580),(8,t127581)])
theorem t88309_ok : checkTreeNode 11 72 10 [1,3,0,7,9,8,6,5,0,2] [] [] t88309 = true := by
  dsimp only [t88309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127579_ok,t127580_ok,t127581_ok]
  decide +kernel
def t88308 : CertTree := (.conflictDup 1 4 5 8)
theorem t88308_ok : checkTreeNode 11 72 10 [1,3,9,7,0,8,6,5,0,2] [] [] t88308 = true := by
  decide +kernel
def t88307 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t88307_ok : checkTreeNode 11 72 10 [1,3,0,7,0,8,6,5,0,2] [9] [] t88307 = true := by
  decide +kernel
def t88306 : CertTree := (.conflictDup 6 8 8 10)
theorem t88306_ok : checkTreeNode 11 72 10 [1,3,0,7,8,0,6,5,9,2] [] [] t88306 = true := by
  decide +kernel
def t88305 : CertTree := (.conflictDup 3 5 5 7)
theorem t88305_ok : checkTreeNode 11 72 10 [1,3,0,7,8,9,6,5,0,2] [] [] t88305 = true := by
  decide +kernel
def t88304 : CertTree := (.branch false t127576 [(5,t127577),(8,t127578)])
theorem t88304_ok : checkTreeNode 11 72 10 [1,3,9,7,8,0,6,5,0,2] [] [] t88304 = true := by
  dsimp only [t88304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127576_ok,t127577_ok,t127578_ok]
  decide +kernel
def t88303 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t88303_ok : checkTreeNode 11 72 10 [1,3,0,7,8,0,6,5,0,2] [9] [] t88303 = true := by
  decide +kernel
def t52984 : CertTree := (.branch false t88347 [(2,t88348),(3,t88349),(4,t88350),(6,t88351)])
theorem t52984_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,0,5,6,2] [] [] t52984 = true := by
  dsimp only [t52984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88347_ok,t88348_ok,t88349_ok,t88350_ok,t88351_ok]
  decide +kernel
def t52983 : CertTree := (.branch false t88342 [(2,t88343),(3,t88344),(5,t88345),(6,t88346)])
theorem t52983_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,0,5,6,2] [] [] t52983 = true := by
  dsimp only [t52983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88342_ok,t88343_ok,t88344_ok,t88345_ok,t88346_ok]
  decide +kernel
def t52982 : CertTree := (.branch false t88337 [(2,t88338),(4,t88339),(5,t88340),(6,t88341)])
theorem t52982_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,0,5,6,2] [] [] t52982 = true := by
  dsimp only [t52982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88337_ok,t88338_ok,t88339_ok,t88340_ok,t88341_ok]
  decide +kernel
def t52981 : CertTree := (.conflictDup 5 7 7 10)
theorem t52981_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,6,5,7,2] [] [] t52981 = true := by
  decide +kernel
def t52980 : CertTree := (.advance 8 10 t88336)
theorem t52980_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,6,5,7,2] [] [] t52980 = true := by
  dsimp only [t52980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88336_ok]
  decide +kernel
def t52979 : CertTree := (.advance 8 10 t88335)
theorem t52979_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,6,5,7,2] [] [] t52979 = true := by
  dsimp only [t52979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88335_ok]
  decide +kernel
def t52978 : CertTree := (.conflictDup 0 3 7 9)
theorem t52978_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,6,5,7,2] [] [] t52978 = true := by
  decide +kernel
def t52977 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t52977_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,6,5,7,2] [8] [] t52977 = true := by
  decide +kernel
def t52976 : CertTree := (.conflictDup 5 7 7 9)
theorem t52976_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,6,5,8,2] [] [] t52976 = true := by
  decide +kernel
def t52975 : CertTree := (.branch false t88331 [(2,t88332),(3,t88333),(8,t88334)])
theorem t52975_ok : checkTreeNode 11 72 9 [1,3,0,0,8,7,6,5,0,2] [] [] t52975 = true := by
  dsimp only [t52975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88331_ok,t88332_ok,t88333_ok,t88334_ok]
  decide +kernel
def t52974 : CertTree := (.branch false t88327 [(2,t88328),(4,t88329),(8,t88330)])
theorem t52974_ok : checkTreeNode 11 72 9 [1,3,0,8,0,7,6,5,0,2] [] [] t52974 = true := by
  dsimp only [t52974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88327_ok,t88328_ok,t88329_ok,t88330_ok]
  decide +kernel
def t52973 : CertTree := (.conflictDup 1 3 6 8)
theorem t52973_ok : checkTreeNode 11 72 9 [1,3,8,0,0,7,6,5,0,2] [] [] t52973 = true := by
  decide +kernel
def t52972 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t52972_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,6,5,0,2] [8] [] t52972 = true := by
  decide +kernel
def t52971 : CertTree := (.branch false t88323 [(2,t88324),(3,t88325),(5,t88326)])
theorem t52971_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,6,5,8,2] [] [] t52971 = true := by
  dsimp only [t52971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88323_ok,t88324_ok,t88325_ok,t88326_ok]
  decide +kernel
def t52970 : CertTree := (.branch false t88319 [(2,t88320),(3,t88321),(8,t88322)])
theorem t52970_ok : checkTreeNode 11 72 9 [1,3,0,0,7,8,6,5,0,2] [] [] t52970 = true := by
  dsimp only [t52970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88319_ok,t88320_ok,t88321_ok,t88322_ok]
  decide +kernel
def t52969 : CertTree := (.branch false t88315 [(2,t88316),(5,t88317),(8,t88318)])
theorem t52969_ok : checkTreeNode 11 72 9 [1,3,0,8,7,0,6,5,0,2] [] [] t52969 = true := by
  dsimp only [t52969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88315_ok,t88316_ok,t88317_ok,t88318_ok]
  decide +kernel
def t52968 : CertTree := (.conflictDup 1 3 6 8)
theorem t52968_ok : checkTreeNode 11 72 9 [1,3,8,0,7,0,6,5,0,2] [] [] t52968 = true := by
  decide +kernel
def t52967 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c88e628d2c418820c2),(556,p 0xa94940a49c88e628d24318818c2)] [])
theorem t52967_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,6,5,0,2] [8] [] t52967 = true := by
  decide +kernel
def t52966 : CertTree := (.branch false t88311 [(2,t88312),(4,t88313),(5,t88314)])
theorem t52966_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,6,5,8,2] [] [] t52966 = true := by
  dsimp only [t52966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88311_ok,t88312_ok,t88313_ok,t88314_ok]
  decide +kernel
def t52965 : CertTree := (.branch false t88307 [(2,t88308),(4,t88309),(8,t88310)])
theorem t52965_ok : checkTreeNode 11 72 9 [1,3,0,7,0,8,6,5,0,2] [] [] t52965 = true := by
  dsimp only [t52965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88307_ok,t88308_ok,t88309_ok,t88310_ok]
  decide +kernel
def t52964 : CertTree := (.branch false t88303 [(2,t88304),(5,t88305),(8,t88306)])
theorem t52964_ok : checkTreeNode 11 72 9 [1,3,0,7,8,0,6,5,0,2] [] [] t52964 = true := by
  dsimp only [t52964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88303_ok,t88304_ok,t88305_ok,t88306_ok]
  decide +kernel
def t52963 : CertTree := (.conflictDup 1 3 6 8)
theorem t52963_ok : checkTreeNode 11 72 9 [1,3,8,7,0,0,6,5,0,2] [] [] t52963 = true := by
  decide +kernel
def t52962 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t52962_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,6,5,0,2] [8] [] t52962 = true := by
  decide +kernel
def t27060 : CertTree := (.dual 1 [(1,p 0x1a59218c6)] [])
theorem t27060_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,7,5,6,2] [] [] t27060 = true := by
  decide +kernel
def t27059 : CertTree := (.advance 8 10 t52984)
theorem t27059_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,0,5,6,2] [] [] t27059 = true := by
  dsimp only [t27059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52984_ok]
  decide +kernel
def t27058 : CertTree := (.advance 8 10 t52983)
theorem t27058_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,0,5,6,2] [] [] t27058 = true := by
  dsimp only [t27058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52983_ok]
  decide +kernel
def t27057 : CertTree := (.advance 8 10 t52982)
theorem t27057_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,0,5,6,2] [] [] t27057 = true := by
  dsimp only [t27057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52982_ok]
  decide +kernel
def t27056 : CertTree := (.conflictDup 0 3 7 9)
theorem t27056_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,0,5,6,2] [] [] t27056 = true := by
  decide +kernel
def t27055 : CertTree := (.dual 5 [(1,p 0x4cd2c924318818c2),(1,p 0x79a59218c6),(1,p 0x1e6962108),(1,p 0x63182108)] [])
theorem t27055_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,0,5,6,2] [7] [] t27055 = true := by
  decide +kernel
def t27054 : CertTree := (.branch false t52977 [(2,t52978),(3,t52979),(4,t52980),(5,t52981)])
theorem t27054_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,6,5,7,2] [] [] t27054 = true := by
  dsimp only [t27054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52977_ok,t52978_ok,t52979_ok,t52980_ok,t52981_ok]
  decide +kernel
def t27053 : CertTree := (.branch false t52972 [(2,t52973),(3,t52974),(4,t52975),(8,t52976)])
theorem t27053_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,6,5,0,2] [] [] t27053 = true := by
  dsimp only [t27053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52972_ok,t52973_ok,t52974_ok,t52975_ok,t52976_ok]
  decide +kernel
def t27052 : CertTree := (.branch false t52967 [(2,t52968),(3,t52969),(5,t52970),(8,t52971)])
theorem t27052_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,6,5,0,2] [] [] t27052 = true := by
  dsimp only [t27052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52967_ok,t52968_ok,t52969_ok,t52970_ok,t52971_ok]
  decide +kernel
def t27051 : CertTree := (.branch false t52962 [(2,t52963),(4,t52964),(5,t52965),(8,t52966)])
theorem t27051_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,6,5,0,2] [] [] t27051 = true := by
  dsimp only [t27051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52962_ok,t52963_ok,t52964_ok,t52965_ok,t52966_ok]
  decide +kernel
def t27050 : CertTree := (.conflictDup 0 3 6 8)
theorem t27050_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,6,5,0,2] [] [] t27050 = true := by
  decide +kernel
def t27049 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t27049_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,6,5,0,2] [7] [] t27049 = true := by
  decide +kernel
def t11102 : CertTree := (.dual 2 [(1,p 0x99e6962108),(1,p 0x1e6962108)] [])
theorem t11102_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,0,0,5,2] [] [] t11102 = true := by
  decide +kernel
def t11101 : CertTree := (.dual 10000 [(476,p 0x1555134b24418820c2),(476,p 0x154cf34b24418820c2),(1429,p 0x153cf34b1c318818c2),(2381,p 0x1e6962108)] [])
theorem t11101_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,0,5,2] [6] [] t11101 = true := by
  decide +kernel
def t11100 : CertTree := (.branch false t27055 [(2,t27056),(3,t27057),(4,t27058),(5,t27059),(6,t27060)])
theorem t11100_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,5,6,2] [] [] t11100 = true := by
  dsimp only [t11100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27055_ok,t27056_ok,t27057_ok,t27058_ok,t27059_ok,t27060_ok]
  decide +kernel
def t11099 : CertTree := (.branch false t27049 [(2,t27050),(3,t27051),(4,t27052),(5,t27053),(8,t27054)])
theorem t11099_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,6,5,0,2] [] [] t11099 = true := by
  dsimp only [t11099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27049_ok,t27050_ok,t27051_ok,t27052_ok,t27053_ok,t27054_ok]
  decide +kernel
end Pure11L72
