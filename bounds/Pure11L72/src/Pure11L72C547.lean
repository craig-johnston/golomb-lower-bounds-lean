import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215455 : CertTree := (.conflictDup 1 4 7 10)
theorem t215455_ok : checkTreeNode 11 72 14 [2,1,13,5,9,12,6,4,7,8] [] [] t215455 = true := by
  decide +kernel
def t215454 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215454_ok : checkTreeNode 11 72 14 [2,1,0,5,9,12,6,4,7,8] [13] [] t215454 = true := by
  decide +kernel
def t198106 : CertTree := (.branch false t215454 [(2,t215455)])
theorem t198106_ok : checkTreeNode 11 72 13 [2,1,0,5,9,12,6,4,7,8] [] [] t198106 = true := by
  dsimp only [t198106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215454_ok,t215455_ok]
  decide +kernel
def t198105 : CertTree := (.conflictDup 0 3 8 10)
theorem t198105_ok : checkTreeNode 11 72 13 [2,1,12,5,9,0,6,4,7,8] [] [] t198105 = true := by
  decide +kernel
def t198104 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198104_ok : checkTreeNode 11 72 13 [2,1,0,5,9,0,6,4,7,8] [12] [] t198104 = true := by
  decide +kernel
def t170311 : CertTree := (.conflictDup 0 3 8 10)
theorem t170311_ok : checkTreeNode 11 72 12 [2,1,11,5,10,7,9,4,8,6] [] [] t170311 = true := by
  decide +kernel
def t170310 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t170310_ok : checkTreeNode 11 72 12 [2,1,0,5,10,7,9,4,8,6] [11] [] t170310 = true := by
  decide +kernel
def t170309 : CertTree := (.conflictDup 3 6 6 10)
theorem t170309_ok : checkTreeNode 11 72 12 [2,1,0,5,9,11,8,4,6,7] [] [] t170309 = true := by
  decide +kernel
def t170308 : CertTree := (.conflictDup 1 4 7 10)
theorem t170308_ok : checkTreeNode 11 72 12 [2,1,11,5,9,0,8,4,6,7] [] [] t170308 = true := by
  decide +kernel
def t170307 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170307_ok : checkTreeNode 11 72 12 [2,1,0,5,9,0,8,4,6,7] [11] [] t170307 = true := by
  decide +kernel
def t170306 : CertTree := (.conflictDup 4 6 7 10)
theorem t170306_ok : checkTreeNode 11 72 12 [2,1,0,5,7,11,9,4,6,8] [] [] t170306 = true := by
  decide +kernel
def t170305 : CertTree := (.conflictDup 0 3 8 10)
theorem t170305_ok : checkTreeNode 11 72 12 [2,1,11,5,7,0,9,4,6,8] [] [] t170305 = true := by
  decide +kernel
def t170304 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170304_ok : checkTreeNode 11 72 12 [2,1,0,5,7,0,9,4,6,8] [11] [] t170304 = true := by
  decide +kernel
def t170303 : CertTree := (.conflictDup 3 6 6 9)
theorem t170303_ok : checkTreeNode 11 72 12 [2,1,0,5,7,9,11,4,6,8] [] [] t170303 = true := by
  decide +kernel
def t170302 : CertTree := (.conflictDup 0 3 8 10)
theorem t170302_ok : checkTreeNode 11 72 12 [2,1,11,5,7,9,0,4,6,8] [] [] t170302 = true := by
  decide +kernel
def t170301 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170301_ok : checkTreeNode 11 72 12 [2,1,0,5,7,9,0,4,6,8] [11] [] t170301 = true := by
  decide +kernel
def t170300 : CertTree := (.conflictDup 3 6 6 10)
theorem t170300_ok : checkTreeNode 11 72 12 [2,1,0,5,9,11,6,4,8,7] [] [] t170300 = true := by
  decide +kernel
def t170299 : CertTree := (.conflictDup 0 4 7 10)
theorem t170299_ok : checkTreeNode 11 72 12 [2,1,11,5,9,0,6,4,8,7] [] [] t170299 = true := by
  decide +kernel
def t170298 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170298_ok : checkTreeNode 11 72 12 [2,1,0,5,9,0,6,4,8,7] [11] [] t170298 = true := by
  decide +kernel
def t170297 : CertTree := (.branch false t198104 [(2,t198105),(5,t198106)])
theorem t170297_ok : checkTreeNode 11 72 12 [2,1,0,5,9,0,6,4,7,8] [] [] t170297 = true := by
  dsimp only [t170297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198104_ok,t198105_ok,t198106_ok]
  decide +kernel
def t134132 : CertTree := (.conflictDup 4 6 6 9)
theorem t134132_ok : checkTreeNode 11 72 11 [2,1,0,5,9,10,8,4,7,6] [] [] t134132 = true := by
  decide +kernel
def t134131 : CertTree := (.conflictDup 0 3 8 10)
theorem t134131_ok : checkTreeNode 11 72 11 [2,1,10,5,9,0,8,4,7,6] [] [] t134131 = true := by
  decide +kernel
def t134130 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134130_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,8,4,7,6] [10] [] t134130 = true := by
  decide +kernel
def t134129 : CertTree := (.conflictDup 4 6 6 9)
theorem t134129_ok : checkTreeNode 11 72 11 [2,1,0,5,10,9,7,4,8,6] [] [] t134129 = true := by
  decide +kernel
def t134128 : CertTree := (.conflictDup 0 4 7 10)
theorem t134128_ok : checkTreeNode 11 72 11 [2,1,10,5,0,9,7,4,8,6] [] [] t134128 = true := by
  decide +kernel
def t134127 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134127_ok : checkTreeNode 11 72 11 [2,1,0,5,0,9,7,4,8,6] [10] [] t134127 = true := by
  decide +kernel
def t134126 : CertTree := (.conflictDup 3 5 7 9)
theorem t134126_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,7,4,10,6] [] [] t134126 = true := by
  decide +kernel
def t134125 : CertTree := (.conflictDup 1 3 6 8)
theorem t134125_ok : checkTreeNode 11 72 11 [2,1,10,5,9,8,7,4,0,6] [] [] t134125 = true := by
  decide +kernel
def t134124 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134124_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,7,4,0,6] [10] [] t134124 = true := by
  decide +kernel
def t134123 : CertTree := (.conflictDup 5 7 8 10)
theorem t134123_ok : checkTreeNode 11 72 11 [2,1,0,5,8,9,7,4,10,6] [] [] t134123 = true := by
  decide +kernel
def t134122 : CertTree := (.conflictDup 1 3 6 8)
theorem t134122_ok : checkTreeNode 11 72 11 [2,1,10,5,8,9,7,4,0,6] [] [] t134122 = true := by
  decide +kernel
def t134121 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134121_ok : checkTreeNode 11 72 11 [2,1,0,5,8,9,7,4,0,6] [10] [] t134121 = true := by
  decide +kernel
def t134120 : CertTree := (.branch false t170310 [(2,t170311)])
theorem t134120_ok : checkTreeNode 11 72 11 [2,1,0,5,10,7,9,4,8,6] [] [] t134120 = true := by
  dsimp only [t134120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170310_ok,t170311_ok]
  decide +kernel
def t134119 : CertTree := (.conflictDup 0 4 7 10)
theorem t134119_ok : checkTreeNode 11 72 11 [2,1,10,5,0,7,9,4,8,6] [] [] t134119 = true := by
  decide +kernel
def t134118 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134118_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,9,4,8,6] [10] [] t134118 = true := by
  decide +kernel
def t134117 : CertTree := (.conflictDup 4 6 8 10)
theorem t134117_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,8,4,10,6] [] [] t134117 = true := by
  decide +kernel
def t134116 : CertTree := (.conflictDup 2 4 5 7)
theorem t134116_ok : checkTreeNode 11 72 11 [2,1,10,5,9,7,8,4,0,6] [] [] t134116 = true := by
  decide +kernel
def t134115 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134115_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,8,4,0,6] [10] [] t134115 = true := by
  decide +kernel
def t134114 : CertTree := (.conflictDup 3 6 7 10)
theorem t134114_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,9,4,10,6] [] [] t134114 = true := by
  decide +kernel
def t134113 : CertTree := (.conflictDup 0 3 6 8)
theorem t134113_ok : checkTreeNode 11 72 11 [2,1,10,5,7,8,9,4,0,6] [] [] t134113 = true := by
  decide +kernel
def t134112 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134112_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,9,4,0,6] [10] [] t134112 = true := by
  decide +kernel
def t134111 : CertTree := (.branch false t170307 [(2,t170308),(5,t170309)])
theorem t134111_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,8,4,6,7] [] [] t134111 = true := by
  dsimp only [t134111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170307_ok,t170308_ok,t170309_ok]
  decide +kernel
def t134110 : CertTree := (.branch false t170304 [(2,t170305),(5,t170306)])
theorem t134110_ok : checkTreeNode 11 72 11 [2,1,0,5,7,0,9,4,6,8] [] [] t134110 = true := by
  dsimp only [t134110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170304_ok,t170305_ok,t170306_ok]
  decide +kernel
def t134109 : CertTree := (.branch false t170301 [(2,t170302),(6,t170303)])
theorem t134109_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,0,4,6,8] [] [] t134109 = true := by
  dsimp only [t134109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170301_ok,t170302_ok,t170303_ok]
  decide +kernel
def t134108 : CertTree := (.branch false t170298 [(2,t170299),(5,t170300)])
theorem t134108_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,6,4,8,7] [] [] t134108 = true := by
  dsimp only [t134108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170298_ok,t170299_ok,t170300_ok]
  decide +kernel
def t134107 : CertTree := (.advance 7 9 t170297)
theorem t134107_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,6,4,7,8] [] [] t134107 = true := by
  dsimp only [t134107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170297_ok]
  decide +kernel
def t134106 : CertTree := (.conflictDup 4 6 8 10)
theorem t134106_ok : checkTreeNode 11 72 11 [2,1,0,5,10,6,8,4,9,7] [] [] t134106 = true := by
  decide +kernel
def t134105 : CertTree := (.conflictDup 1 4 8 10)
theorem t134105_ok : checkTreeNode 11 72 11 [2,1,10,5,0,6,8,4,9,7] [] [] t134105 = true := by
  decide +kernel
def t134104 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134104_ok : checkTreeNode 11 72 11 [2,1,0,5,0,6,8,4,9,7] [10] [] t134104 = true := by
  decide +kernel
def t134103 : CertTree := (.conflictDup 5 7 8 10)
theorem t134103_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,10,4,7,9] [] [] t134103 = true := by
  decide +kernel
def t134102 : CertTree := (.conflictDup 1 4 8 10)
theorem t134102_ok : checkTreeNode 11 72 11 [2,1,10,5,8,6,0,4,7,9] [] [] t134102 = true := by
  decide +kernel
def t134101 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134101_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,0,4,7,9] [10] [] t134101 = true := by
  decide +kernel
def t134100 : CertTree := (.conflictDup 5 7 7 10)
theorem t134100_ok : checkTreeNode 11 72 11 [2,1,0,5,6,10,9,4,8,7] [] [] t134100 = true := by
  decide +kernel
def t134099 : CertTree := (.conflictDup 2 4 8 10)
theorem t134099_ok : checkTreeNode 11 72 11 [2,1,10,5,6,0,9,4,8,7] [] [] t134099 = true := by
  decide +kernel
def t134098 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134098_ok : checkTreeNode 11 72 11 [2,1,0,5,6,0,9,4,8,7] [10] [] t134098 = true := by
  decide +kernel
def t134097 : CertTree := (.conflictDup 4 6 8 10)
theorem t134097_ok : checkTreeNode 11 72 11 [2,1,0,5,6,10,8,4,9,7] [] [] t134097 = true := by
  decide +kernel
def t134096 : CertTree := (.conflictDup 1 4 8 10)
theorem t134096_ok : checkTreeNode 11 72 11 [2,1,10,5,6,0,8,4,9,7] [] [] t134096 = true := by
  decide +kernel
def t134095 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134095_ok : checkTreeNode 11 72 11 [2,1,0,5,6,0,8,4,9,7] [10] [] t134095 = true := by
  decide +kernel
def t134094 : CertTree := (.conflictDup 4 6 6 8)
theorem t134094_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,10,4,9,7] [] [] t134094 = true := by
  decide +kernel
def t134093 : CertTree := (.conflictDup 1 4 8 10)
theorem t134093_ok : checkTreeNode 11 72 11 [2,1,10,5,6,8,0,4,9,7] [] [] t134093 = true := by
  decide +kernel
def t134092 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134092_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,0,4,9,7] [10] [] t134092 = true := by
  decide +kernel
def t94908 : CertTree := (.conflictDup 5 7 7 10)
theorem t94908_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,8,4,7,6] [] [] t94908 = true := by
  decide +kernel
def t94907 : CertTree := (.branch false t134130 [(2,t134131),(5,t134132)])
theorem t94907_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,8,4,7,6] [] [] t94907 = true := by
  dsimp only [t94907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134130_ok,t134131_ok,t134132_ok]
  decide +kernel
def t94906 : CertTree := (.conflictDup 0 4 7 10)
theorem t94906_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,8,4,7,6] [] [] t94906 = true := by
  decide +kernel
def t94905 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94905_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,8,4,7,6] [9] [] t94905 = true := by
  decide +kernel
def t94904 : CertTree := (.conflictDup 6 8 8 10)
theorem t94904_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,9,4,7,6] [] [] t94904 = true := by
  decide +kernel
def t94903 : CertTree := (.conflictDup 4 6 7 10)
theorem t94903_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,0,4,7,6] [] [] t94903 = true := by
  decide +kernel
def t94902 : CertTree := (.conflictDup 0 4 7 10)
theorem t94902_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,0,4,7,6] [] [] t94902 = true := by
  decide +kernel
def t94901 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94901_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,0,4,7,6] [9] [] t94901 = true := by
  decide +kernel
def t94900 : CertTree := (.branch false t134127 [(2,t134128),(4,t134129)])
theorem t94900_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,7,4,8,6] [] [] t94900 = true := by
  dsimp only [t94900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134127_ok,t134128_ok,t134129_ok]
  decide +kernel
def t94899 : CertTree := (.conflictDup 3 5 8 10)
theorem t94899_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,7,4,8,6] [] [] t94899 = true := by
  decide +kernel
def t94898 : CertTree := (.conflictDup 2 4 8 10)
theorem t94898_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,7,4,8,6] [] [] t94898 = true := by
  decide +kernel
def t94897 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94897_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,7,4,8,6] [9] [] t94897 = true := by
  decide +kernel
def t94896 : CertTree := (.conflictDup 5 7 8 10)
theorem t94896_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,7,4,9,6] [] [] t94896 = true := by
  decide +kernel
def t94895 : CertTree := (.branch false t134124 [(2,t134125),(8,t134126)])
theorem t94895_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,7,4,0,6] [] [] t94895 = true := by
  dsimp only [t94895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134124_ok,t134125_ok,t134126_ok]
  decide +kernel
def t94894 : CertTree := (.conflictDup 1 4 5 7)
theorem t94894_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,7,4,0,6] [] [] t94894 = true := by
  decide +kernel
def t94893 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94893_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,7,4,0,6] [9] [] t94893 = true := by
  decide +kernel
def t94892 : CertTree := (.conflictDup 3 5 7 9)
theorem t94892_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,7,4,9,6] [] [] t94892 = true := by
  decide +kernel
def t94891 : CertTree := (.branch false t134121 [(2,t134122),(8,t134123)])
theorem t94891_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,7,4,0,6] [] [] t94891 = true := by
  dsimp only [t94891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134121_ok,t134122_ok,t134123_ok]
  decide +kernel
def t94890 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t94890_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,7,4,0,6] [] [] t94890 = true := by
  decide +kernel
def t94889 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94889_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,7,4,0,6] [9] [] t94889 = true := by
  decide +kernel
def t94888 : CertTree := (.branch false t134118 [(2,t134119),(4,t134120)])
theorem t94888_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,9,4,8,6] [] [] t94888 = true := by
  dsimp only [t94888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134118_ok,t134119_ok,t134120_ok]
  decide +kernel
def t94887 : CertTree := (.conflictDup 3 5 8 10)
theorem t94887_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,0,4,8,6] [] [] t94887 = true := by
  decide +kernel
def t94886 : CertTree := (.conflictDup 2 4 8 10)
theorem t94886_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,0,4,8,6] [] [] t94886 = true := by
  decide +kernel
def t94885 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94885_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,0,4,8,6] [9] [] t94885 = true := by
  decide +kernel
def t94884 : CertTree := (.conflictDup 5 7 8 10)
theorem t94884_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,8,4,9,6] [] [] t94884 = true := by
  decide +kernel
def t94883 : CertTree := (.branch false t134115 [(2,t134116),(8,t134117)])
theorem t94883_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,8,4,0,6] [] [] t94883 = true := by
  dsimp only [t94883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134115_ok,t134116_ok,t134117_ok]
  decide +kernel
def t94882 : CertTree := (.conflictDup 0 3 6 8)
theorem t94882_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,8,4,0,6] [] [] t94882 = true := by
  decide +kernel
def t94881 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94881_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,8,4,0,6] [9] [] t94881 = true := by
  decide +kernel
def t94880 : CertTree := (.conflictDup 4 6 8 10)
theorem t94880_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,4,9,6] [] [] t94880 = true := by
  decide +kernel
def t94879 : CertTree := (.conflictDup 3 5 6 8)
theorem t94879_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,9,4,0,6] [] [] t94879 = true := by
  decide +kernel
def t94878 : CertTree := (.conflictDup 1 4 4 6)
theorem t94878_ok : checkTreeNode 11 72 10 [2,1,9,5,8,7,0,4,0,6] [] [] t94878 = true := by
  decide +kernel
def t94877 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94877_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,4,0,6] [9] [] t94877 = true := by
  decide +kernel
def t94876 : CertTree := (.conflictDup 4 6 8 10)
theorem t94876_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,4,9,6] [] [] t94876 = true := by
  decide +kernel
def t94875 : CertTree := (.branch false t134112 [(2,t134113),(8,t134114)])
theorem t94875_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,9,4,0,6] [] [] t94875 = true := by
  dsimp only [t94875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134112_ok,t134113_ok,t134114_ok]
  decide +kernel
def t94874 : CertTree := (.conflictDup 1 4 4 6)
theorem t94874_ok : checkTreeNode 11 72 10 [2,1,9,5,7,8,0,4,0,6] [] [] t94874 = true := by
  decide +kernel
def t94873 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94873_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,4,0,6] [9] [] t94873 = true := by
  decide +kernel
def t94872 : CertTree := (.conflictDup 5 7 7 10)
theorem t94872_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,8,4,6,7] [] [] t94872 = true := by
  decide +kernel
def t94871 : CertTree := (.advance 7 9 t134111)
theorem t94871_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,8,4,6,7] [] [] t94871 = true := by
  dsimp only [t94871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134111_ok]
  decide +kernel
def t94870 : CertTree := (.conflictDup 0 4 7 10)
theorem t94870_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,8,4,6,7] [] [] t94870 = true := by
  decide +kernel
def t94869 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94869_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,8,4,6,7] [9] [] t94869 = true := by
  decide +kernel
def t94868 : CertTree := (.conflictDup 6 8 8 10)
theorem t94868_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,9,4,6,7] [] [] t94868 = true := by
  decide +kernel
def t94867 : CertTree := (.conflictDup 4 6 7 10)
theorem t94867_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,0,4,6,7] [] [] t94867 = true := by
  decide +kernel
def t94866 : CertTree := (.conflictDup 0 4 7 10)
theorem t94866_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,0,4,6,7] [] [] t94866 = true := by
  decide +kernel
def t94865 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94865_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,0,4,6,7] [9] [] t94865 = true := by
  decide +kernel
def t94864 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94864_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,7,4,6,8] [] [] t94864 = true := by
  decide +kernel
def t94863 : CertTree := (.conflictDup 3 5 8 10)
theorem t94863_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,7,4,6,8] [] [] t94863 = true := by
  decide +kernel
def t94862 : CertTree := (.conflictDup 2 4 8 10)
theorem t94862_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,7,4,6,8] [] [] t94862 = true := by
  decide +kernel
def t94861 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94861_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,7,4,6,8] [9] [] t94861 = true := by
  decide +kernel
def t94860 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t94860_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,9,4,6,8] [] [] t94860 = true := by
  decide +kernel
def t94859 : CertTree := (.conflictDup 3 5 8 10)
theorem t94859_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,0,4,6,8] [] [] t94859 = true := by
  decide +kernel
def t94858 : CertTree := (.conflictDup 2 4 8 10)
theorem t94858_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,0,4,6,8] [] [] t94858 = true := by
  decide +kernel
def t94857 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94857_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,0,4,6,8] [9] [] t94857 = true := by
  decide +kernel
def t94856 : CertTree := (.conflictDup 4 6 8 10)
theorem t94856_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,4,6,9] [] [] t94856 = true := by
  decide +kernel
def t94855 : CertTree := (.conflictDup 3 5 6 8)
theorem t94855_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,9,4,6,0] [] [] t94855 = true := by
  decide +kernel
def t94854 : CertTree := (.conflictDup 1 3 7 9)
theorem t94854_ok : checkTreeNode 11 72 10 [2,1,9,5,8,7,0,4,6,0] [] [] t94854 = true := by
  decide +kernel
def t94853 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94853_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,4,6,0] [9] [] t94853 = true := by
  decide +kernel
def t94852 : CertTree := (.advance 7 9 t134110)
theorem t94852_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,9,4,6,8] [] [] t94852 = true := by
  dsimp only [t94852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134110_ok]
  decide +kernel
def t94851 : CertTree := (.advance 7 9 t134109)
theorem t94851_ok : checkTreeNode 11 72 10 [2,1,0,5,7,9,0,4,6,8] [] [] t94851 = true := by
  dsimp only [t94851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134109_ok]
  decide +kernel
def t94850 : CertTree := (.conflictDup 2 4 8 10)
theorem t94850_ok : checkTreeNode 11 72 10 [2,1,9,5,7,0,0,4,6,8] [] [] t94850 = true := by
  decide +kernel
def t94849 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94849_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,0,4,6,8] [9] [] t94849 = true := by
  decide +kernel
def t94848 : CertTree := (.conflictDup 4 6 8 10)
theorem t94848_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,4,6,9] [] [] t94848 = true := by
  decide +kernel
def t94847 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t94847_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,9,4,6,0] [] [] t94847 = true := by
  decide +kernel
def t94846 : CertTree := (.conflictDup 1 3 7 9)
theorem t94846_ok : checkTreeNode 11 72 10 [2,1,9,5,7,8,0,4,6,0] [] [] t94846 = true := by
  decide +kernel
def t94845 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94845_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,4,6,0] [9] [] t94845 = true := by
  decide +kernel
def t94844 : CertTree := (.conflictDup 5 7 8 10)
theorem t94844_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,6,4,8,7] [] [] t94844 = true := by
  decide +kernel
def t94843 : CertTree := (.advance 6 8 t134108)
theorem t94843_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,6,4,8,7] [] [] t94843 = true := by
  dsimp only [t94843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134108_ok]
  decide +kernel
def t94842 : CertTree := (.conflictDup 1 4 8 10)
theorem t94842_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,6,4,8,7] [] [] t94842 = true := by
  decide +kernel
def t94841 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94841_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,6,4,8,7] [9] [] t94841 = true := by
  decide +kernel
def t94840 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94840_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,6,4,9,7] [] [] t94840 = true := by
  decide +kernel
def t94839 : CertTree := (.conflictDup 3 5 5 7)
theorem t94839_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,6,4,0,7] [] [] t94839 = true := by
  decide +kernel
def t94838 : CertTree := (.conflictDup 1 3 6 8)
theorem t94838_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,6,4,0,7] [] [] t94838 = true := by
  decide +kernel
def t94837 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94837_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,6,4,0,7] [9] [] t94837 = true := by
  decide +kernel
def t94836 : CertTree := (.conflictDup 3 5 7 9)
theorem t94836_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,6,4,9,7] [] [] t94836 = true := by
  decide +kernel
def t94835 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t94835_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,6,4,0,7] [] [] t94835 = true := by
  decide +kernel
def t94834 : CertTree := (.conflictDup 1 3 6 8)
theorem t94834_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,6,4,0,7] [] [] t94834 = true := by
  decide +kernel
def t94833 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94833_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,6,4,0,7] [9] [] t94833 = true := by
  decide +kernel
def t94832 : CertTree := (.conflictDup 5 7 8 10)
theorem t94832_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,6,4,7,8] [] [] t94832 = true := by
  decide +kernel
def t94831 : CertTree := (.advance 6 8 t134107)
theorem t94831_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,6,4,7,8] [] [] t94831 = true := by
  dsimp only [t94831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134107_ok]
  decide +kernel
def t94830 : CertTree := (.conflictDup 1 4 8 10)
theorem t94830_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,6,4,7,8] [] [] t94830 = true := by
  decide +kernel
def t94829 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94829_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,6,4,7,8] [9] [] t94829 = true := by
  decide +kernel
def t94828 : CertTree := (.conflictDup 5 7 8 10)
theorem t94828_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,9,4,8,7] [] [] t94828 = true := by
  decide +kernel
def t94827 : CertTree := (.conflictDup 4 6 8 10)
theorem t94827_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,0,4,8,7] [] [] t94827 = true := by
  decide +kernel
def t94826 : CertTree := (.conflictDup 1 4 8 10)
theorem t94826_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,0,4,8,7] [] [] t94826 = true := by
  decide +kernel
def t94825 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94825_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,0,4,8,7] [9] [] t94825 = true := by
  decide +kernel
def t94824 : CertTree := (.branch false t134104 [(2,t134105),(4,t134106)])
theorem t94824_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,8,4,9,7] [] [] t94824 = true := by
  dsimp only [t94824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134104_ok,t134105_ok,t134106_ok]
  decide +kernel
def t94823 : CertTree := (.conflictDup 3 5 5 7)
theorem t94823_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,8,4,0,7] [] [] t94823 = true := by
  decide +kernel
def t94822 : CertTree := (.conflictDup 0 3 6 8)
theorem t94822_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,8,4,0,7] [] [] t94822 = true := by
  decide +kernel
def t94821 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94821_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,8,4,0,7] [9] [] t94821 = true := by
  decide +kernel
def t94820 : CertTree := (.conflictDup 3 5 7 9)
theorem t94820_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,4,9,7] [] [] t94820 = true := by
  decide +kernel
def t94819 : CertTree := (.conflictDup 3 5 6 8)
theorem t94819_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,9,4,0,7] [] [] t94819 = true := by
  decide +kernel
def t94818 : CertTree := (.conflictDup 2 4 4 6)
theorem t94818_ok : checkTreeNode 11 72 10 [2,1,9,5,8,6,0,4,0,7] [] [] t94818 = true := by
  decide +kernel
def t94817 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94817_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,4,0,7] [9] [] t94817 = true := by
  decide +kernel
def t94816 : CertTree := (.conflictDup 5 7 8 10)
theorem t94816_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,9,4,7,8] [] [] t94816 = true := by
  decide +kernel
def t94815 : CertTree := (.conflictDup 4 6 8 10)
theorem t94815_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,0,4,7,8] [] [] t94815 = true := by
  decide +kernel
def t94814 : CertTree := (.conflictDup 1 4 8 10)
theorem t94814_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,0,4,7,8] [] [] t94814 = true := by
  decide +kernel
def t94813 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94813_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,0,4,7,8] [9] [] t94813 = true := by
  decide +kernel
def t94812 : CertTree := (.branch false t134101 [(2,t134102),(6,t134103)])
theorem t94812_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,4,7,9] [] [] t94812 = true := by
  dsimp only [t94812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134101_ok,t134102_ok,t134103_ok]
  decide +kernel
def t94811 : CertTree := (.conflictDup 3 5 6 8)
theorem t94811_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,9,4,7,0] [] [] t94811 = true := by
  decide +kernel
def t94810 : CertTree := (.conflictDup 2 4 4 6)
theorem t94810_ok : checkTreeNode 11 72 10 [2,1,9,5,8,6,0,4,7,0] [] [] t94810 = true := by
  decide +kernel
def t94809 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94809_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,4,7,0] [9] [] t94809 = true := by
  decide +kernel
def t94808 : CertTree := (.branch false t134098 [(2,t134099),(5,t134100)])
theorem t94808_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,9,4,8,7] [] [] t94808 = true := by
  dsimp only [t94808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134098_ok,t134099_ok,t134100_ok]
  decide +kernel
def t94807 : CertTree := (.conflictDup 4 6 8 10)
theorem t94807_ok : checkTreeNode 11 72 10 [2,1,0,5,6,9,0,4,8,7] [] [] t94807 = true := by
  decide +kernel
def t94806 : CertTree := (.conflictDup 1 4 8 10)
theorem t94806_ok : checkTreeNode 11 72 10 [2,1,9,5,6,0,0,4,8,7] [] [] t94806 = true := by
  decide +kernel
def t94805 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94805_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,0,4,8,7] [9] [] t94805 = true := by
  decide +kernel
def t94804 : CertTree := (.branch false t134095 [(2,t134096),(5,t134097)])
theorem t94804_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,8,4,9,7] [] [] t94804 = true := by
  dsimp only [t94804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134095_ok,t134096_ok,t134097_ok]
  decide +kernel
def t94803 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t94803_ok : checkTreeNode 11 72 10 [2,1,0,5,6,9,8,4,0,7] [] [] t94803 = true := by
  decide +kernel
def t94802 : CertTree := (.conflictDup 0 3 6 8)
theorem t94802_ok : checkTreeNode 11 72 10 [2,1,9,5,6,0,8,4,0,7] [] [] t94802 = true := by
  decide +kernel
def t94801 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94801_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,8,4,0,7] [9] [] t94801 = true := by
  decide +kernel
def t94800 : CertTree := (.branch false t134092 [(2,t134093),(6,t134094)])
theorem t94800_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,0,4,9,7] [] [] t94800 = true := by
  dsimp only [t94800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134092_ok,t134093_ok,t134094_ok]
  decide +kernel
def t94799 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t94799_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,9,4,0,7] [] [] t94799 = true := by
  decide +kernel
def t94798 : CertTree := (.conflictDup 2 4 4 6)
theorem t94798_ok : checkTreeNode 11 72 10 [2,1,9,5,6,8,0,4,0,7] [] [] t94798 = true := by
  decide +kernel
def t94797 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94797_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,0,4,0,7] [9] [] t94797 = true := by
  decide +kernel
def t57790 : CertTree := (.branch false t94905 [(2,t94906),(4,t94907),(5,t94908)])
theorem t57790_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,8,4,7,6] [] [] t57790 = true := by
  dsimp only [t57790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94905_ok,t94906_ok,t94907_ok,t94908_ok]
  decide +kernel
def t57789 : CertTree := (.branch false t94901 [(2,t94902),(4,t94903),(6,t94904)])
theorem t57789_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,0,4,7,6] [] [] t57789 = true := by
  dsimp only [t57789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94901_ok,t94902_ok,t94903_ok,t94904_ok]
  decide +kernel
def t57788 : CertTree := (.conflictDup 3 5 8 10)
theorem t57788_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,0,4,7,6] [] [] t57788 = true := by
  decide +kernel
def t57787 : CertTree := (.conflictDup 2 4 8 10)
theorem t57787_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,0,4,7,6] [] [] t57787 = true := by
  decide +kernel
def t57786 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57786_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,0,4,7,6] [8] [] t57786 = true := by
  decide +kernel
def t57785 : CertTree := (.branch false t94897 [(2,t94898),(4,t94899),(5,t94900)])
theorem t57785_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,4,8,6] [] [] t57785 = true := by
  dsimp only [t57785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94897_ok,t94898_ok,t94899_ok,t94900_ok]
  decide +kernel
def t57784 : CertTree := (.branch false t94893 [(2,t94894),(4,t94895),(8,t94896)])
theorem t57784_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,7,4,0,6] [] [] t57784 = true := by
  dsimp only [t57784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94893_ok,t94894_ok,t94895_ok,t94896_ok]
  decide +kernel
def t57783 : CertTree := (.branch false t94889 [(2,t94890),(5,t94891),(8,t94892)])
theorem t57783_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,7,4,0,6] [] [] t57783 = true := by
  dsimp only [t57783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94889_ok,t94890_ok,t94891_ok,t94892_ok]
  decide +kernel
def t57782 : CertTree := (.conflictDup 0 3 6 8)
theorem t57782_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,7,4,0,6] [] [] t57782 = true := by
  decide +kernel
def t57781 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57781_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,4,0,6] [8] [] t57781 = true := by
  decide +kernel
def t57780 : CertTree := (.branch false t94885 [(2,t94886),(4,t94887),(6,t94888)])
theorem t57780_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,4,8,6] [] [] t57780 = true := by
  dsimp only [t57780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94885_ok,t94886_ok,t94887_ok,t94888_ok]
  decide +kernel
def t57779 : CertTree := (.branch false t94881 [(2,t94882),(4,t94883),(8,t94884)])
theorem t57779_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,8,4,0,6] [] [] t57779 = true := by
  dsimp only [t57779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94881_ok,t94882_ok,t94883_ok,t94884_ok]
  decide +kernel
def t57778 : CertTree := (.branch false t94877 [(2,t94878),(6,t94879),(8,t94880)])
theorem t57778_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,0,4,0,6] [] [] t57778 = true := by
  dsimp only [t57778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94877_ok,t94878_ok,t94879_ok,t94880_ok]
  decide +kernel
def t57777 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57777_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,0,4,0,6] [] [] t57777 = true := by
  decide +kernel
def t57776 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57776_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,4,0,6] [8] [] t57776 = true := by
  decide +kernel
def t57775 : CertTree := (.conflictDup 3 5 7 9)
theorem t57775_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,4,8,6] [] [] t57775 = true := by
  decide +kernel
def t57774 : CertTree := (.conflictDup 3 5 6 8)
theorem t57774_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,8,4,0,6] [] [] t57774 = true := by
  decide +kernel
def t57773 : CertTree := (.branch false t94873 [(2,t94874),(6,t94875),(8,t94876)])
theorem t57773_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,0,4,0,6] [] [] t57773 = true := by
  dsimp only [t57773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94873_ok,t94874_ok,t94875_ok,t94876_ok]
  decide +kernel
def t57772 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t57772_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,0,4,0,6] [] [] t57772 = true := by
  decide +kernel
def t57771 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t57771_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,4,0,6] [8] [] t57771 = true := by
  decide +kernel
def t57770 : CertTree := (.branch false t94869 [(2,t94870),(4,t94871),(5,t94872)])
theorem t57770_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,8,4,6,7] [] [] t57770 = true := by
  dsimp only [t57770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94869_ok,t94870_ok,t94871_ok,t94872_ok]
  decide +kernel
def t57769 : CertTree := (.branch false t94865 [(2,t94866),(4,t94867),(6,t94868)])
theorem t57769_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,0,4,6,7] [] [] t57769 = true := by
  dsimp only [t57769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94865_ok,t94866_ok,t94867_ok,t94868_ok]
  decide +kernel
def t57768 : CertTree := (.conflictDup 3 5 8 10)
theorem t57768_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,0,4,6,7] [] [] t57768 = true := by
  decide +kernel
def t57767 : CertTree := (.conflictDup 2 4 8 10)
theorem t57767_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,0,4,6,7] [] [] t57767 = true := by
  decide +kernel
def t57766 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57766_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,0,4,6,7] [8] [] t57766 = true := by
  decide +kernel
def t57765 : CertTree := (.branch false t94861 [(2,t94862),(4,t94863),(5,t94864)])
theorem t57765_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,4,6,8] [] [] t57765 = true := by
  dsimp only [t57765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94861_ok,t94862_ok,t94863_ok,t94864_ok]
  decide +kernel
def t57764 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57764_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,7,4,6,0] [] [] t57764 = true := by
  decide +kernel
def t57763 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t57763_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,7,4,6,0] [] [] t57763 = true := by
  decide +kernel
def t57762 : CertTree := (.conflictDup 0 3 6 8)
theorem t57762_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,7,4,6,0] [] [] t57762 = true := by
  decide +kernel
def t57761 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t57761_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,4,6,0] [8] [] t57761 = true := by
  decide +kernel
def t57760 : CertTree := (.branch false t94857 [(2,t94858),(4,t94859),(6,t94860)])
theorem t57760_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,4,6,8] [] [] t57760 = true := by
  dsimp only [t57760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94857_ok,t94858_ok,t94859_ok,t94860_ok]
  decide +kernel
def t57759 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57759_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,8,4,6,0] [] [] t57759 = true := by
  decide +kernel
def t57758 : CertTree := (.branch false t94853 [(2,t94854),(6,t94855),(9,t94856)])
theorem t57758_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,0,4,6,0] [] [] t57758 = true := by
  dsimp only [t57758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94853_ok,t94854_ok,t94855_ok,t94856_ok]
  decide +kernel
def t57757 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57757_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,0,4,6,0] [] [] t57757 = true := by
  decide +kernel
def t57756 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57756_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,4,6,0] [8] [] t57756 = true := by
  decide +kernel
def t57755 : CertTree := (.branch false t94849 [(2,t94850),(5,t94851),(6,t94852)])
theorem t57755_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,4,6,8] [] [] t57755 = true := by
  dsimp only [t57755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94849_ok,t94850_ok,t94851_ok,t94852_ok]
  decide +kernel
def t57754 : CertTree := (.conflictDup 3 5 6 8)
theorem t57754_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,8,4,6,0] [] [] t57754 = true := by
  decide +kernel
def t57753 : CertTree := (.branch false t94845 [(2,t94846),(6,t94847),(9,t94848)])
theorem t57753_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,0,4,6,0] [] [] t57753 = true := by
  dsimp only [t57753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94845_ok,t94846_ok,t94847_ok,t94848_ok]
  decide +kernel
def t57752 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t57752_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,0,4,6,0] [] [] t57752 = true := by
  decide +kernel
def t57751 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t57751_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,4,6,0] [8] [] t57751 = true := by
  decide +kernel
def t57750 : CertTree := (.branch false t94841 [(2,t94842),(4,t94843),(5,t94844)])
theorem t57750_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,4,8,7] [] [] t57750 = true := by
  dsimp only [t57750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94841_ok,t94842_ok,t94843_ok,t94844_ok]
  decide +kernel
def t57749 : CertTree := (.branch false t94837 [(2,t94838),(4,t94839),(8,t94840)])
theorem t57749_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,6,4,0,7] [] [] t57749 = true := by
  dsimp only [t57749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94837_ok,t94838_ok,t94839_ok,t94840_ok]
  decide +kernel
def t57748 : CertTree := (.branch false t94833 [(2,t94834),(5,t94835),(8,t94836)])
theorem t57748_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,6,4,0,7] [] [] t57748 = true := by
  dsimp only [t57748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94833_ok,t94834_ok,t94835_ok,t94836_ok]
  decide +kernel
def t57747 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t57747_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,6,4,0,7] [] [] t57747 = true := by
  decide +kernel
def t57746 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57746_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,4,0,7] [8] [] t57746 = true := by
  decide +kernel
def t57745 : CertTree := (.branch false t94829 [(2,t94830),(4,t94831),(5,t94832)])
theorem t57745_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,4,7,8] [] [] t57745 = true := by
  dsimp only [t57745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94829_ok,t94830_ok,t94831_ok,t94832_ok]
  decide +kernel
def t57744 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57744_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,6,4,7,0] [] [] t57744 = true := by
  decide +kernel
def t57743 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t57743_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,6,4,7,0] [] [] t57743 = true := by
  decide +kernel
def t57742 : CertTree := (.conflictDup 0 3 7 9)
theorem t57742_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,6,4,7,0] [] [] t57742 = true := by
  decide +kernel
def t57741 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t57741_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,4,7,0] [8] [] t57741 = true := by
  decide +kernel
def t57740 : CertTree := (.branch false t94825 [(2,t94826),(4,t94827),(6,t94828)])
theorem t57740_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,4,8,7] [] [] t57740 = true := by
  dsimp only [t57740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94825_ok,t94826_ok,t94827_ok,t94828_ok]
  decide +kernel
def t57739 : CertTree := (.branch false t94821 [(2,t94822),(4,t94823),(8,t94824)])
theorem t57739_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,8,4,0,7] [] [] t57739 = true := by
  dsimp only [t57739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94821_ok,t94822_ok,t94823_ok,t94824_ok]
  decide +kernel
def t57738 : CertTree := (.branch false t94817 [(2,t94818),(6,t94819),(8,t94820)])
theorem t57738_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,0,4,0,7] [] [] t57738 = true := by
  dsimp only [t57738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94817_ok,t94818_ok,t94819_ok,t94820_ok]
  decide +kernel
def t57737 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57737_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,0,4,0,7] [] [] t57737 = true := by
  decide +kernel
def t57736 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57736_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,4,0,7] [8] [] t57736 = true := by
  decide +kernel
def t57735 : CertTree := (.branch false t94813 [(2,t94814),(4,t94815),(6,t94816)])
theorem t57735_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,4,7,8] [] [] t57735 = true := by
  dsimp only [t57735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94813_ok,t94814_ok,t94815_ok,t94816_ok]
  decide +kernel
def t57734 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57734_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,8,4,7,0] [] [] t57734 = true := by
  decide +kernel
def t57733 : CertTree := (.branch false t94809 [(2,t94810),(6,t94811),(9,t94812)])
theorem t57733_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,0,4,7,0] [] [] t57733 = true := by
  dsimp only [t57733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94809_ok,t94810_ok,t94811_ok,t94812_ok]
  decide +kernel
def t57732 : CertTree := (.conflictDup 0 3 7 9)
theorem t57732_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,0,4,7,0] [] [] t57732 = true := by
  decide +kernel
def t57731 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57731_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,4,7,0] [8] [] t57731 = true := by
  decide +kernel
def t57730 : CertTree := (.branch false t94805 [(2,t94806),(5,t94807),(6,t94808)])
theorem t57730_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,0,4,8,7] [] [] t57730 = true := by
  dsimp only [t57730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94805_ok,t94806_ok,t94807_ok,t94808_ok]
  decide +kernel
def t57729 : CertTree := (.branch false t94801 [(2,t94802),(5,t94803),(8,t94804)])
theorem t57729_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,8,4,0,7] [] [] t57729 = true := by
  dsimp only [t57729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94801_ok,t94802_ok,t94803_ok,t94804_ok]
  decide +kernel
def t57728 : CertTree := (.branch false t94797 [(2,t94798),(6,t94799),(8,t94800)])
theorem t57728_ok : checkTreeNode 11 72 9 [2,1,0,5,6,8,0,4,0,7] [] [] t57728 = true := by
  dsimp only [t57728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94797_ok,t94798_ok,t94799_ok,t94800_ok]
  decide +kernel
def t57727 : CertTree := (.conflictDup 0 3 3 5)
theorem t57727_ok : checkTreeNode 11 72 9 [2,1,8,5,6,0,0,4,0,7] [] [] t57727 = true := by
  decide +kernel
def t57726 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t57726_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,0,4,0,7] [8] [] t57726 = true := by
  decide +kernel
def t29615 : CertTree := (.branch false t57786 [(2,t57787),(4,t57788),(5,t57789),(6,t57790)])
theorem t29615_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,4,7,6] [] [] t29615 = true := by
  dsimp only [t29615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57786_ok,t57787_ok,t57788_ok,t57789_ok,t57790_ok]
  decide +kernel
def t29614 : CertTree := (.branch false t57781 [(2,t57782),(4,t57783),(5,t57784),(8,t57785)])
theorem t29614_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,7,4,0,6] [] [] t29614 = true := by
  dsimp only [t29614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57781_ok,t57782_ok,t57783_ok,t57784_ok,t57785_ok]
  decide +kernel
def t29613 : CertTree := (.branch false t57776 [(2,t57777),(4,t57778),(6,t57779),(8,t57780)])
theorem t29613_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,0,4,0,6] [] [] t29613 = true := by
  dsimp only [t29613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57776_ok,t57777_ok,t57778_ok,t57779_ok,t57780_ok]
  decide +kernel
def t29612 : CertTree := (.branch false t57771 [(2,t57772),(5,t57773),(6,t57774),(8,t57775)])
theorem t29612_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,0,4,0,6] [] [] t29612 = true := by
  dsimp only [t29612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57771_ok,t57772_ok,t57773_ok,t57774_ok,t57775_ok]
  decide +kernel
def t29611 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t29611_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,0,4,0,6] [] [] t29611 = true := by
  decide +kernel
def t29610 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t29610_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,4,0,6] [7] [] t29610 = true := by
  decide +kernel
def t29609 : CertTree := (.branch false t57766 [(2,t57767),(4,t57768),(5,t57769),(6,t57770)])
theorem t29609_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,4,6,7] [] [] t29609 = true := by
  dsimp only [t29609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57766_ok,t57767_ok,t57768_ok,t57769_ok,t57770_ok]
  decide +kernel
def t29608 : CertTree := (.branch false t57761 [(2,t57762),(4,t57763),(5,t57764),(9,t57765)])
theorem t29608_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,7,4,6,0] [] [] t29608 = true := by
  dsimp only [t29608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57761_ok,t57762_ok,t57763_ok,t57764_ok,t57765_ok]
  decide +kernel
def t29607 : CertTree := (.branch false t57756 [(2,t57757),(4,t57758),(6,t57759),(9,t57760)])
theorem t29607_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,0,4,6,0] [] [] t29607 = true := by
  dsimp only [t29607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57756_ok,t57757_ok,t57758_ok,t57759_ok,t57760_ok]
  decide +kernel
def t29606 : CertTree := (.branch false t57751 [(2,t57752),(5,t57753),(6,t57754),(9,t57755)])
theorem t29606_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,0,4,6,0] [] [] t29606 = true := by
  dsimp only [t29606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57751_ok,t57752_ok,t57753_ok,t57754_ok,t57755_ok]
  decide +kernel
def t29605 : CertTree := (.conflictDup 0 3 7 9)
theorem t29605_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,0,4,6,0] [] [] t29605 = true := by
  decide +kernel
def t29604 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t29604_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,4,6,0] [7] [] t29604 = true := by
  decide +kernel
def t29603 : CertTree := (.branch false t57746 [(2,t57747),(4,t57748),(5,t57749),(8,t57750)])
theorem t29603_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,4,0,7] [] [] t29603 = true := by
  dsimp only [t29603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57746_ok,t57747_ok,t57748_ok,t57749_ok,t57750_ok]
  decide +kernel
def t29602 : CertTree := (.branch false t57741 [(2,t57742),(4,t57743),(5,t57744),(9,t57745)])
theorem t29602_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,4,7,0] [] [] t29602 = true := by
  dsimp only [t29602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57741_ok,t57742_ok,t57743_ok,t57744_ok,t57745_ok]
  decide +kernel
def t29601 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29601_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,6,4,0,0] [] [] t29601 = true := by
  decide +kernel
def t29600 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29600_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,6,4,0,0] [] [] t29600 = true := by
  decide +kernel
def t29599 : CertTree := (.conflictDup 0 3 6 8)
theorem t29599_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,6,4,0,0] [] [] t29599 = true := by
  decide +kernel
def t29598 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t29598_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,4,0,0] [7] [] t29598 = true := by
  decide +kernel
def t29597 : CertTree := (.branch false t57736 [(2,t57737),(4,t57738),(6,t57739),(8,t57740)])
theorem t29597_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,4,0,7] [] [] t29597 = true := by
  dsimp only [t29597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57736_ok,t57737_ok,t57738_ok,t57739_ok,t57740_ok]
  decide +kernel
def t29596 : CertTree := (.branch false t57731 [(2,t57732),(4,t57733),(6,t57734),(9,t57735)])
theorem t29596_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,4,7,0] [] [] t29596 = true := by
  dsimp only [t29596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57731_ok,t57732_ok,t57733_ok,t57734_ok,t57735_ok]
  decide +kernel
def t29595 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29595_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,7,4,0,0] [] [] t29595 = true := by
  decide +kernel
def t29594 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29594_ok : checkTreeNode 11 72 8 [2,1,0,5,7,6,0,4,0,0] [] [] t29594 = true := by
  decide +kernel
def t29593 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29593_ok : checkTreeNode 11 72 8 [2,1,7,5,0,6,0,4,0,0] [] [] t29593 = true := by
  decide +kernel
def t29592 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29592_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,4,0,0] [7] [] t29592 = true := by
  decide +kernel
def t29591 : CertTree := (.branch false t57726 [(2,t57727),(5,t57728),(6,t57729),(8,t57730)])
theorem t29591_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,4,0,7] [] [] t29591 = true := by
  dsimp only [t29591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57726_ok,t57727_ok,t57728_ok,t57729_ok,t57730_ok]
  decide +kernel
def t29590 : CertTree := (.conflictDup 3 5 7 9)
theorem t29590_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,4,7,0] [] [] t29590 = true := by
  decide +kernel
def t29589 : CertTree := (.conflictDup 3 5 6 8)
theorem t29589_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,7,4,0,0] [] [] t29589 = true := by
  decide +kernel
def t29588 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29588_ok : checkTreeNode 11 72 8 [2,1,0,5,6,7,0,4,0,0] [] [] t29588 = true := by
  decide +kernel
def t29587 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t29587_ok : checkTreeNode 11 72 8 [2,1,7,5,6,0,0,4,0,0] [] [] t29587 = true := by
  decide +kernel
def t29586 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t29586_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,4,0,0] [7] [] t29586 = true := by
  decide +kernel
def t12262 : CertTree := (.branch false t29610 [(2,t29611),(4,t29612),(5,t29613),(6,t29614),(8,t29615)])
theorem t12262_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,4,0,6] [] [] t12262 = true := by
  dsimp only [t12262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29610_ok,t29611_ok,t29612_ok,t29613_ok,t29614_ok,t29615_ok]
  decide +kernel
def t12261 : CertTree := (.branch false t29604 [(2,t29605),(4,t29606),(5,t29607),(6,t29608),(9,t29609)])
theorem t12261_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,4,6,0] [] [] t12261 = true := by
  dsimp only [t12261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29604_ok,t29605_ok,t29606_ok,t29607_ok,t29608_ok,t29609_ok]
  decide +kernel
def t12260 : CertTree := (.branch false t29598 [(2,t29599),(4,t29600),(5,t29601),(8,t29602),(9,t29603)])
theorem t12260_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,6,4,0,0] [] [] t12260 = true := by
  dsimp only [t12260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29598_ok,t29599_ok,t29600_ok,t29601_ok,t29602_ok,t29603_ok]
  decide +kernel
def t12259 : CertTree := (.branch false t29592 [(2,t29593),(4,t29594),(6,t29595),(8,t29596),(9,t29597)])
theorem t12259_ok : checkTreeNode 11 72 7 [2,1,0,5,0,6,0,4,0,0] [] [] t12259 = true := by
  dsimp only [t12259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29592_ok,t29593_ok,t29594_ok,t29595_ok,t29596_ok,t29597_ok]
  decide +kernel
def t12258 : CertTree := (.branch false t29586 [(2,t29587),(5,t29588),(6,t29589),(8,t29590),(9,t29591)])
theorem t12258_ok : checkTreeNode 11 72 7 [2,1,0,5,6,0,0,4,0,0] [] [] t12258 = true := by
  dsimp only [t12258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29586_ok,t29587_ok,t29588_ok,t29589_ok,t29590_ok,t29591_ok]
  decide +kernel
def t12257 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t12257_ok : checkTreeNode 11 72 7 [2,1,6,5,0,0,0,4,0,0] [] [] t12257 = true := by
  decide +kernel
def t12256 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t12256_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,4,0,0] [6] [] t12256 = true := by
  decide +kernel
def t3836 : CertTree := (.branch false t12256 [(2,t12257),(4,t12258),(5,t12259),(6,t12260),(8,t12261),(9,t12262)])
theorem t3836_ok : checkTreeNode 11 72 6 [2,1,0,5,0,0,0,4,0,0] [] [] t3836 = true := by
  dsimp only [t3836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12256_ok,t12257_ok,t12258_ok,t12259_ok,t12260_ok,t12261_ok,t12262_ok]
  decide +kernel
end Pure11L72
