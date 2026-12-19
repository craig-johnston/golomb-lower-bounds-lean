import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230199 : CertTree := (.conflictDup 1 5 6 10)
theorem t230199_ok : checkTreeNode 11 72 18 [4,1,17,8,3,7,6,9,12,2] [] [] t230199 = true := by
  decide +kernel
def t230198 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230198_ok : checkTreeNode 11 72 18 [4,1,0,8,3,7,6,9,12,2] [17] [] t230198 = true := by
  decide +kernel
def t229537 : CertTree := (.branch false t230198 [(2,t230199)])
theorem t229537_ok : checkTreeNode 11 72 17 [4,1,0,8,3,7,6,9,12,2] [] [] t229537 = true := by
  dsimp only [t229537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230198_ok,t230199_ok]
  decide +kernel
def t227836 : CertTree := (.advance 4 7 t229537)
theorem t227836_ok : checkTreeNode 11 72 16 [4,1,0,8,3,7,6,9,12,2] [] [] t227836 = true := by
  dsimp only [t227836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229537_ok]
  decide +kernel
def t227835 : CertTree := (.conflictDup 2 5 7 10)
theorem t227835_ok : checkTreeNode 11 72 16 [4,1,7,15,3,10,6,14,9,2] [] [] t227835 = true := by
  decide +kernel
def t227834 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227834_ok : checkTreeNode 11 72 16 [4,1,7,0,3,10,6,14,9,2] [15] [] t227834 = true := by
  decide +kernel
def t227833 : CertTree := (.conflictDup 0 4 7 10)
theorem t227833_ok : checkTreeNode 11 72 16 [4,1,7,14,3,10,6,15,9,2] [] [] t227833 = true := by
  decide +kernel
def t227832 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227832_ok : checkTreeNode 11 72 16 [4,1,7,14,3,10,6,0,9,2] [15] [] t227832 = true := by
  decide +kernel
def t224585 : CertTree := (.advance 6 8 t227836)
theorem t224585_ok : checkTreeNode 11 72 15 [4,1,0,8,3,7,6,9,12,2] [] [] t224585 = true := by
  dsimp only [t224585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227836_ok]
  decide +kernel
def t224584 : CertTree := (.branch false t227834 [(3,t227835)])
theorem t224584_ok : checkTreeNode 11 72 15 [4,1,7,0,3,10,6,14,9,2] [] [] t224584 = true := by
  dsimp only [t224584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227834_ok,t227835_ok]
  decide +kernel
def t224583 : CertTree := (.branch false t227832 [(7,t227833)])
theorem t224583_ok : checkTreeNode 11 72 15 [4,1,7,14,3,10,6,0,9,2] [] [] t224583 = true := by
  dsimp only [t224583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227832_ok,t227833_ok]
  decide +kernel
def t224582 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t224582_ok : checkTreeNode 11 72 15 [4,1,7,0,3,10,6,0,9,2] [14] [] t224582 = true := by
  decide +kernel
def t217146 : CertTree := (.conflictDup 4 6 6 8)
theorem t217146_ok : checkTreeNode 11 72 14 [4,1,7,0,3,13,10,6,9,2] [] [] t217146 = true := by
  decide +kernel
def t217145 : CertTree := (.conflictDup 0 4 6 9)
theorem t217145_ok : checkTreeNode 11 72 14 [4,1,7,13,3,0,10,6,9,2] [] [] t217145 = true := by
  decide +kernel
def t217144 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217144_ok : checkTreeNode 11 72 14 [4,1,7,0,3,0,10,6,9,2] [13] [] t217144 = true := by
  decide +kernel
def t217143 : CertTree := (.advance 8 10 t224585)
theorem t217143_ok : checkTreeNode 11 72 14 [4,1,0,8,3,7,6,9,12,2] [] [] t217143 = true := by
  dsimp only [t217143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224585_ok]
  decide +kernel
def t217142 : CertTree := (.conflictDup 0 4 6 10)
theorem t217142_ok : checkTreeNode 11 72 14 [4,1,13,7,3,12,6,8,9,2] [] [] t217142 = true := by
  decide +kernel
def t217141 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217141_ok : checkTreeNode 11 72 14 [4,1,0,7,3,12,6,8,9,2] [13] [] t217141 = true := by
  decide +kernel
def t217140 : CertTree := (.conflictDup 5 7 7 9)
theorem t217140_ok : checkTreeNode 11 72 14 [4,1,7,0,3,13,6,10,9,2] [] [] t217140 = true := by
  decide +kernel
def t217139 : CertTree := (.conflictDup 1 4 7 10)
theorem t217139_ok : checkTreeNode 11 72 14 [4,1,7,13,3,0,6,10,9,2] [] [] t217139 = true := by
  decide +kernel
def t217138 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217138_ok : checkTreeNode 11 72 14 [4,1,7,0,3,0,6,10,9,2] [13] [] t217138 = true := by
  decide +kernel
def t217137 : CertTree := (.branch false t224582 [(3,t224583),(7,t224584)])
theorem t217137_ok : checkTreeNode 11 72 14 [4,1,7,0,3,10,6,0,9,2] [] [] t217137 = true := by
  dsimp only [t217137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224582_ok,t224583_ok,t224584_ok]
  decide +kernel
def t202145 : CertTree := (.conflictDup 3 5 7 10)
theorem t202145_ok : checkTreeNode 11 72 13 [4,1,0,12,3,8,10,6,7,2] [] [] t202145 = true := by
  decide +kernel
def t202144 : CertTree := (.conflictDup 1 3 7 9)
theorem t202144_ok : checkTreeNode 11 72 13 [4,1,12,0,3,8,10,6,7,2] [] [] t202144 = true := by
  decide +kernel
def t202143 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202143_ok : checkTreeNode 11 72 13 [4,1,0,0,3,8,10,6,7,2] [12] [] t202143 = true := by
  decide +kernel
def t202142 : CertTree := (.conflictDup 4 6 7 10)
theorem t202142_ok : checkTreeNode 11 72 13 [4,1,0,8,3,12,10,6,7,2] [] [] t202142 = true := by
  decide +kernel
def t202141 : CertTree := (.conflictDup 1 3 7 9)
theorem t202141_ok : checkTreeNode 11 72 13 [4,1,12,8,3,0,10,6,7,2] [] [] t202141 = true := by
  decide +kernel
def t202140 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t202140_ok : checkTreeNode 11 72 13 [4,1,0,8,3,0,10,6,7,2] [12] [] t202140 = true := by
  decide +kernel
def t202139 : CertTree := (.conflictDup 0 3 8 10)
theorem t202139_ok : checkTreeNode 11 72 13 [4,1,9,0,3,8,7,6,12,2] [] [] t202139 = true := by
  decide +kernel
def t202138 : CertTree := (.conflictDup 2 4 5 8)
theorem t202138_ok : checkTreeNode 11 72 13 [4,1,9,12,3,8,7,6,0,2] [] [] t202138 = true := by
  decide +kernel
def t202137 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202137_ok : checkTreeNode 11 72 13 [4,1,9,0,3,8,7,6,0,2] [12] [] t202137 = true := by
  decide +kernel
def t202136 : CertTree := (.conflictDup 3 6 7 9)
theorem t202136_ok : checkTreeNode 11 72 13 [4,1,0,8,3,7,9,6,12,2] [] [] t202136 = true := by
  decide +kernel
def t202135 : CertTree := (.conflictDup 0 4 4 8)
theorem t202135_ok : checkTreeNode 11 72 13 [4,1,12,8,3,7,9,6,0,2] [] [] t202135 = true := by
  decide +kernel
def t202134 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202134_ok : checkTreeNode 11 72 13 [4,1,0,8,3,7,9,6,0,2] [12] [] t202134 = true := by
  decide +kernel
def t202133 : CertTree := (.conflictDup 5 7 7 9)
theorem t202133_ok : checkTreeNode 11 72 13 [4,1,8,0,3,7,11,6,12,2] [] [] t202133 = true := by
  decide +kernel
def t202132 : CertTree := (.conflictDup 1 5 5 8)
theorem t202132_ok : checkTreeNode 11 72 13 [4,1,8,12,3,7,11,6,0,2] [] [] t202132 = true := by
  decide +kernel
def t202131 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202131_ok : checkTreeNode 11 72 13 [4,1,8,0,3,7,11,6,0,2] [12] [] t202131 = true := by
  decide +kernel
def t202130 : CertTree := (.conflictDup 4 6 7 9)
theorem t202130_ok : checkTreeNode 11 72 13 [4,1,0,7,3,12,8,6,9,2] [] [] t202130 = true := by
  decide +kernel
def t202129 : CertTree := (.conflictDup 0 3 7 10)
theorem t202129_ok : checkTreeNode 11 72 13 [4,1,12,7,3,0,8,6,9,2] [] [] t202129 = true := by
  decide +kernel
def t202128 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202128_ok : checkTreeNode 11 72 13 [4,1,0,7,3,0,8,6,9,2] [12] [] t202128 = true := by
  decide +kernel
def t202127 : CertTree := (.conflictDup 4 7 7 10)
theorem t202127_ok : checkTreeNode 11 72 13 [4,1,0,7,3,8,9,6,12,2] [] [] t202127 = true := by
  decide +kernel
def t202126 : CertTree := (.conflictDup 1 5 5 8)
theorem t202126_ok : checkTreeNode 11 72 13 [4,1,12,7,3,8,9,6,0,2] [] [] t202126 = true := by
  decide +kernel
def t202125 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202125_ok : checkTreeNode 11 72 13 [4,1,0,7,3,8,9,6,0,2] [12] [] t202125 = true := by
  decide +kernel
def t202124 : CertTree := (.branch false t217144 [(3,t217145),(5,t217146)])
theorem t202124_ok : checkTreeNode 11 72 13 [4,1,7,0,3,0,10,6,9,2] [] [] t202124 = true := by
  dsimp only [t202124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217144_ok,t217145_ok,t217146_ok]
  decide +kernel
def t202123 : CertTree := (.conflictDup 3 6 7 10)
theorem t202123_ok : checkTreeNode 11 72 13 [4,1,0,10,3,8,6,12,7,2] [] [] t202123 = true := by
  decide +kernel
def t202122 : CertTree := (.conflictDup 0 3 4 7)
theorem t202122_ok : checkTreeNode 11 72 13 [4,1,12,10,3,8,6,0,7,2] [] [] t202122 = true := by
  decide +kernel
def t202121 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t202121_ok : checkTreeNode 11 72 13 [4,1,0,10,3,8,6,0,7,2] [12] [] t202121 = true := by
  decide +kernel
def t202120 : CertTree := (.conflictDup 3 6 6 9)
theorem t202120_ok : checkTreeNode 11 72 13 [4,1,0,8,3,12,6,10,7,2] [] [] t202120 = true := by
  decide +kernel
def t202119 : CertTree := (.conflictDup 0 3 7 9)
theorem t202119_ok : checkTreeNode 11 72 13 [4,1,12,8,3,0,6,10,7,2] [] [] t202119 = true := by
  decide +kernel
def t202118 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t202118_ok : checkTreeNode 11 72 13 [4,1,0,8,3,0,6,10,7,2] [12] [] t202118 = true := by
  decide +kernel
def t202117 : CertTree := (.conflictDup 3 6 7 10)
theorem t202117_ok : checkTreeNode 11 72 13 [4,1,0,8,3,10,6,12,7,2] [] [] t202117 = true := by
  decide +kernel
def t202116 : CertTree := (.conflictDup 1 3 4 6)
theorem t202116_ok : checkTreeNode 11 72 13 [4,1,12,8,3,10,6,0,7,2] [] [] t202116 = true := by
  decide +kernel
def t202115 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t202115_ok : checkTreeNode 11 72 13 [4,1,0,8,3,10,6,0,7,2] [12] [] t202115 = true := by
  decide +kernel
def t202114 : CertTree := (.advance 5 7 t217143)
theorem t202114_ok : checkTreeNode 11 72 13 [4,1,0,8,3,7,6,9,12,2] [] [] t202114 = true := by
  dsimp only [t202114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217143_ok]
  decide +kernel
def t202113 : CertTree := (.conflictDup 1 3 5 7)
theorem t202113_ok : checkTreeNode 11 72 13 [4,1,12,8,3,7,6,9,0,2] [] [] t202113 = true := by
  decide +kernel
def t202112 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202112_ok : checkTreeNode 11 72 13 [4,1,0,8,3,7,6,9,0,2] [12] [] t202112 = true := by
  decide +kernel
def t202111 : CertTree := (.branch false t217141 [(2,t217142)])
theorem t202111_ok : checkTreeNode 11 72 13 [4,1,0,7,3,12,6,8,9,2] [] [] t202111 = true := by
  dsimp only [t202111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217141_ok,t217142_ok]
  decide +kernel
def t202110 : CertTree := (.conflictDup 2 4 7 10)
theorem t202110_ok : checkTreeNode 11 72 13 [4,1,12,7,3,0,6,8,9,2] [] [] t202110 = true := by
  decide +kernel
def t202109 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202109_ok : checkTreeNode 11 72 13 [4,1,0,7,3,0,6,8,9,2] [12] [] t202109 = true := by
  decide +kernel
def t202108 : CertTree := (.conflictDup 5 7 8 10)
theorem t202108_ok : checkTreeNode 11 72 13 [4,1,0,7,3,8,6,9,12,2] [] [] t202108 = true := by
  decide +kernel
def t202107 : CertTree := (.conflictDup 1 5 5 8)
theorem t202107_ok : checkTreeNode 11 72 13 [4,1,12,7,3,8,6,9,0,2] [] [] t202107 = true := by
  decide +kernel
def t202106 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202106_ok : checkTreeNode 11 72 13 [4,1,0,7,3,8,6,9,0,2] [12] [] t202106 = true := by
  decide +kernel
def t202105 : CertTree := (.branch false t217138 [(3,t217139),(5,t217140)])
theorem t202105_ok : checkTreeNode 11 72 13 [4,1,7,0,3,0,6,10,9,2] [] [] t202105 = true := by
  dsimp only [t202105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217138_ok,t217139_ok,t217140_ok]
  decide +kernel
def t202104 : CertTree := (.advance 4 6 t217137)
theorem t202104_ok : checkTreeNode 11 72 13 [4,1,7,0,3,10,6,0,9,2] [] [] t202104 = true := by
  dsimp only [t202104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217137_ok]
  decide +kernel
def t175753 : CertTree := (.branch false t202143 [(2,t202144),(3,t202145)])
theorem t175753_ok : checkTreeNode 11 72 12 [4,1,0,0,3,8,10,6,7,2] [] [] t175753 = true := by
  dsimp only [t175753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202143_ok,t202144_ok,t202145_ok]
  decide +kernel
def t175752 : CertTree := (.branch false t202140 [(2,t202141),(5,t202142)])
theorem t175752_ok : checkTreeNode 11 72 12 [4,1,0,8,3,0,10,6,7,2] [] [] t175752 = true := by
  dsimp only [t175752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202140_ok,t202141_ok,t202142_ok]
  decide +kernel
def t175751 : CertTree := (.conflictDup 4 6 7 9)
theorem t175751_ok : checkTreeNode 11 72 12 [4,1,0,9,3,11,7,6,8,2] [] [] t175751 = true := by
  decide +kernel
def t175750 : CertTree := (.conflictDup 0 3 7 10)
theorem t175750_ok : checkTreeNode 11 72 12 [4,1,11,9,3,0,7,6,8,2] [] [] t175750 = true := by
  decide +kernel
def t175749 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175749_ok : checkTreeNode 11 72 12 [4,1,0,9,3,0,7,6,8,2] [11] [] t175749 = true := by
  decide +kernel
def t175748 : CertTree := (.branch false t202137 [(3,t202138),(8,t202139)])
theorem t175748_ok : checkTreeNode 11 72 12 [4,1,9,0,3,8,7,6,0,2] [] [] t175748 = true := by
  dsimp only [t175748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202137_ok,t202138_ok,t202139_ok]
  decide +kernel
def t175747 : CertTree := (.conflictDup 3 6 7 10)
theorem t175747_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,8,6,11,2] [] [] t175747 = true := by
  decide +kernel
def t175746 : CertTree := (.conflictDup 1 4 5 8)
theorem t175746_ok : checkTreeNode 11 72 12 [4,1,11,9,3,7,8,6,0,2] [] [] t175746 = true := by
  decide +kernel
def t175745 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175745_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,8,6,0,2] [11] [] t175745 = true := by
  decide +kernel
def t175744 : CertTree := (.branch false t202134 [(2,t202135),(8,t202136)])
theorem t175744_ok : checkTreeNode 11 72 12 [4,1,0,8,3,7,9,6,0,2] [] [] t175744 = true := by
  dsimp only [t175744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202134_ok,t202135_ok,t202136_ok]
  decide +kernel
def t175743 : CertTree := (.conflictDup 0 3 8 10)
theorem t175743_ok : checkTreeNode 11 72 12 [4,1,8,0,3,7,0,6,11,2] [] [] t175743 = true := by
  decide +kernel
def t175742 : CertTree := (.branch false t202131 [(3,t202132),(8,t202133)])
theorem t175742_ok : checkTreeNode 11 72 12 [4,1,8,0,3,7,11,6,0,2] [] [] t175742 = true := by
  dsimp only [t175742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202131_ok,t202132_ok,t202133_ok]
  decide +kernel
def t175741 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t175741_ok : checkTreeNode 11 72 12 [4,1,8,11,3,7,0,6,0,2] [] [] t175741 = true := by
  decide +kernel
def t175740 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t175740_ok : checkTreeNode 11 72 12 [4,1,8,0,3,7,0,6,0,2] [11] [] t175740 = true := by
  decide +kernel
def t175739 : CertTree := (.branch false t202128 [(2,t202129),(5,t202130)])
theorem t175739_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,8,6,9,2] [] [] t175739 = true := by
  dsimp only [t175739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202128_ok,t202129_ok,t202130_ok]
  decide +kernel
def t175738 : CertTree := (.conflictDup 3 6 7 10)
theorem t175738_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,8,6,11,2] [] [] t175738 = true := by
  decide +kernel
def t175737 : CertTree := (.conflictDup 0 4 5 8)
theorem t175737_ok : checkTreeNode 11 72 12 [4,1,11,7,3,9,8,6,0,2] [] [] t175737 = true := by
  decide +kernel
def t175736 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175736_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,8,6,0,2] [11] [] t175736 = true := by
  decide +kernel
def t175735 : CertTree := (.branch false t202125 [(2,t202126),(8,t202127)])
theorem t175735_ok : checkTreeNode 11 72 12 [4,1,0,7,3,8,9,6,0,2] [] [] t175735 = true := by
  dsimp only [t175735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202125_ok,t202126_ok,t202127_ok]
  decide +kernel
def t175734 : CertTree := (.advance 0 3 t202124)
theorem t175734_ok : checkTreeNode 11 72 12 [4,1,7,0,3,0,10,6,9,2] [] [] t175734 = true := by
  dsimp only [t175734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202124_ok]
  decide +kernel
def t175733 : CertTree := (.conflictDup 4 6 8 10)
theorem t175733_ok : checkTreeNode 11 72 12 [4,1,7,0,3,10,9,6,11,2] [] [] t175733 = true := by
  decide +kernel
def t175732 : CertTree := (.conflictDup 1 4 5 7)
theorem t175732_ok : checkTreeNode 11 72 12 [4,1,7,11,3,10,9,6,0,2] [] [] t175732 = true := by
  decide +kernel
def t175731 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175731_ok : checkTreeNode 11 72 12 [4,1,7,0,3,10,9,6,0,2] [11] [] t175731 = true := by
  decide +kernel
def t175730 : CertTree := (.conflictDup 3 5 6 8)
theorem t175730_ok : checkTreeNode 11 72 12 [4,1,0,11,3,10,6,8,7,2] [] [] t175730 = true := by
  decide +kernel
def t175729 : CertTree := (.conflictDup 0 3 5 7)
theorem t175729_ok : checkTreeNode 11 72 12 [4,1,11,0,3,10,6,8,7,2] [] [] t175729 = true := by
  decide +kernel
def t175728 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t175728_ok : checkTreeNode 11 72 12 [4,1,0,0,3,10,6,8,7,2] [11] [] t175728 = true := by
  decide +kernel
def t175727 : CertTree := (.conflictDup 5 7 7 10)
theorem t175727_ok : checkTreeNode 11 72 12 [4,1,0,10,3,11,6,8,7,2] [] [] t175727 = true := by
  decide +kernel
def t175726 : CertTree := (.conflictDup 2 4 6 9)
theorem t175726_ok : checkTreeNode 11 72 12 [4,1,11,10,3,0,6,8,7,2] [] [] t175726 = true := by
  decide +kernel
def t175725 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t175725_ok : checkTreeNode 11 72 12 [4,1,0,10,3,0,6,8,7,2] [11] [] t175725 = true := by
  decide +kernel
def t175724 : CertTree := (.branch false t202121 [(2,t202122),(7,t202123)])
theorem t175724_ok : checkTreeNode 11 72 12 [4,1,0,10,3,8,6,0,7,2] [] [] t175724 = true := by
  dsimp only [t175724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202121_ok,t202122_ok,t202123_ok]
  decide +kernel
def t175723 : CertTree := (.branch false t202118 [(2,t202119),(5,t202120)])
theorem t175723_ok : checkTreeNode 11 72 12 [4,1,0,8,3,0,6,10,7,2] [] [] t175723 = true := by
  dsimp only [t175723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202118_ok,t202119_ok,t202120_ok]
  decide +kernel
def t175722 : CertTree := (.branch false t202115 [(2,t202116),(7,t202117)])
theorem t175722_ok : checkTreeNode 11 72 12 [4,1,0,8,3,10,6,0,7,2] [] [] t175722 = true := by
  dsimp only [t175722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202115_ok,t202116_ok,t202117_ok]
  decide +kernel
def t175721 : CertTree := (.conflictDup 5 7 7 10)
theorem t175721_ok : checkTreeNode 11 72 12 [4,1,0,9,3,11,6,7,8,2] [] [] t175721 = true := by
  decide +kernel
def t175720 : CertTree := (.conflictDup 2 5 6 10)
theorem t175720_ok : checkTreeNode 11 72 12 [4,1,11,9,3,0,6,7,8,2] [] [] t175720 = true := by
  decide +kernel
def t175719 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175719_ok : checkTreeNode 11 72 12 [4,1,0,9,3,0,6,7,8,2] [11] [] t175719 = true := by
  decide +kernel
def t175718 : CertTree := (.conflictDup 5 7 8 10)
theorem t175718_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,6,8,11,2] [] [] t175718 = true := by
  decide +kernel
def t175717 : CertTree := (.conflictDup 1 4 5 8)
theorem t175717_ok : checkTreeNode 11 72 12 [4,1,11,9,3,7,6,8,0,2] [] [] t175717 = true := by
  decide +kernel
def t175716 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175716_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,6,8,0,2] [11] [] t175716 = true := by
  decide +kernel
def t175715 : CertTree := (.branch false t202112 [(2,t202113),(8,t202114)])
theorem t175715_ok : checkTreeNode 11 72 12 [4,1,0,8,3,7,6,9,0,2] [] [] t175715 = true := by
  dsimp only [t175715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202112_ok,t202113_ok,t202114_ok]
  decide +kernel
def t175714 : CertTree := (.branch false t202109 [(2,t202110),(5,t202111)])
theorem t175714_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,6,8,9,2] [] [] t175714 = true := by
  dsimp only [t175714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202109_ok,t202110_ok,t202111_ok]
  decide +kernel
def t175713 : CertTree := (.conflictDup 3 6 7 9)
theorem t175713_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,6,8,11,2] [] [] t175713 = true := by
  decide +kernel
def t175712 : CertTree := (.conflictDup 0 4 5 8)
theorem t175712_ok : checkTreeNode 11 72 12 [4,1,11,7,3,9,6,8,0,2] [] [] t175712 = true := by
  decide +kernel
def t175711 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175711_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,6,8,0,2] [11] [] t175711 = true := by
  decide +kernel
def t175710 : CertTree := (.branch false t202106 [(2,t202107),(8,t202108)])
theorem t175710_ok : checkTreeNode 11 72 12 [4,1,0,7,3,8,6,9,0,2] [] [] t175710 = true := by
  dsimp only [t175710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202106_ok,t202107_ok,t202108_ok]
  decide +kernel
def t175709 : CertTree := (.advance 0 3 t202105)
theorem t175709_ok : checkTreeNode 11 72 12 [4,1,7,0,3,0,6,10,9,2] [] [] t175709 = true := by
  dsimp only [t175709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202105_ok]
  decide +kernel
def t175708 : CertTree := (.advance 0 3 t202104)
theorem t175708_ok : checkTreeNode 11 72 12 [4,1,7,0,3,10,6,0,9,2] [] [] t175708 = true := by
  dsimp only [t175708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202104_ok]
  decide +kernel
def t175707 : CertTree := (.conflictDup 4 6 8 10)
theorem t175707_ok : checkTreeNode 11 72 12 [4,1,7,0,3,10,6,9,11,2] [] [] t175707 = true := by
  decide +kernel
def t175706 : CertTree := (.conflictDup 1 4 4 7)
theorem t175706_ok : checkTreeNode 11 72 12 [4,1,7,11,3,10,6,9,0,2] [] [] t175706 = true := by
  decide +kernel
def t175705 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175705_ok : checkTreeNode 11 72 12 [4,1,7,0,3,10,6,9,0,2] [11] [] t175705 = true := by
  decide +kernel
def t141216 : CertTree := (.conflictDup 4 6 7 9)
theorem t141216_ok : checkTreeNode 11 72 11 [4,1,0,0,3,10,8,6,7,2] [] [] t141216 = true := by
  decide +kernel
def t141215 : CertTree := (.conflictDup 3 5 7 9)
theorem t141215_ok : checkTreeNode 11 72 11 [4,1,0,10,3,0,8,6,7,2] [] [] t141215 = true := by
  decide +kernel
def t141214 : CertTree := (.conflictDup 0 3 7 10)
theorem t141214_ok : checkTreeNode 11 72 11 [4,1,10,0,3,0,8,6,7,2] [] [] t141214 = true := by
  decide +kernel
def t141213 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141213_ok : checkTreeNode 11 72 11 [4,1,0,0,3,0,8,6,7,2] [10] [] t141213 = true := by
  decide +kernel
def t141212 : CertTree := (.advance 4 6 t175753)
theorem t141212_ok : checkTreeNode 11 72 11 [4,1,0,0,3,8,10,6,7,2] [] [] t141212 = true := by
  dsimp only [t141212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175753_ok]
  decide +kernel
def t141211 : CertTree := (.conflictDup 3 5 7 9)
theorem t141211_ok : checkTreeNode 11 72 11 [4,1,0,10,3,8,0,6,7,2] [] [] t141211 = true := by
  decide +kernel
def t141210 : CertTree := (.conflictDup 0 3 7 10)
theorem t141210_ok : checkTreeNode 11 72 11 [4,1,10,0,3,8,0,6,7,2] [] [] t141210 = true := by
  decide +kernel
def t141209 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t141209_ok : checkTreeNode 11 72 11 [4,1,0,0,3,8,0,6,7,2] [10] [] t141209 = true := by
  decide +kernel
def t141208 : CertTree := (.advance 3 5 t175752)
theorem t141208_ok : checkTreeNode 11 72 11 [4,1,0,8,3,0,10,6,7,2] [] [] t141208 = true := by
  dsimp only [t141208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175752_ok]
  decide +kernel
def t141207 : CertTree := (.conflictDup 4 6 7 9)
theorem t141207_ok : checkTreeNode 11 72 11 [4,1,0,8,3,10,0,6,7,2] [] [] t141207 = true := by
  decide +kernel
def t141206 : CertTree := (.conflictDup 0 3 7 10)
theorem t141206_ok : checkTreeNode 11 72 11 [4,1,10,8,3,0,0,6,7,2] [] [] t141206 = true := by
  decide +kernel
def t141205 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t141205_ok : checkTreeNode 11 72 11 [4,1,0,8,3,0,0,6,7,2] [10] [] t141205 = true := by
  decide +kernel
def t141204 : CertTree := (.branch false t175749 [(2,t175750),(5,t175751)])
theorem t141204_ok : checkTreeNode 11 72 11 [4,1,0,9,3,0,7,6,8,2] [] [] t141204 = true := by
  dsimp only [t141204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175749_ok,t175750_ok,t175751_ok]
  decide +kernel
def t141203 : CertTree := (.conflictDup 3 5 8 10)
theorem t141203_ok : checkTreeNode 11 72 11 [4,1,0,9,3,8,7,6,10,2] [] [] t141203 = true := by
  decide +kernel
def t141202 : CertTree := (.conflictDup 0 3 5 7)
theorem t141202_ok : checkTreeNode 11 72 11 [4,1,10,9,3,8,7,6,0,2] [] [] t141202 = true := by
  decide +kernel
def t141201 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141201_ok : checkTreeNode 11 72 11 [4,1,0,9,3,8,7,6,0,2] [10] [] t141201 = true := by
  decide +kernel
def t141200 : CertTree := (.advance 4 6 t175748)
theorem t141200_ok : checkTreeNode 11 72 11 [4,1,9,0,3,8,7,6,0,2] [] [] t141200 = true := by
  dsimp only [t141200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175748_ok]
  decide +kernel
def t141199 : CertTree := (.conflictDup 4 6 8 10)
theorem t141199_ok : checkTreeNode 11 72 11 [4,1,0,8,3,9,7,6,10,2] [] [] t141199 = true := by
  decide +kernel
def t141198 : CertTree := (.conflictDup 1 5 5 8)
theorem t141198_ok : checkTreeNode 11 72 11 [4,1,10,8,3,9,7,6,0,2] [] [] t141198 = true := by
  decide +kernel
def t141197 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141197_ok : checkTreeNode 11 72 11 [4,1,0,8,3,9,7,6,0,2] [10] [] t141197 = true := by
  decide +kernel
def t141196 : CertTree := (.branch false t175745 [(2,t175746),(8,t175747)])
theorem t141196_ok : checkTreeNode 11 72 11 [4,1,0,9,3,7,8,6,0,2] [] [] t141196 = true := by
  dsimp only [t141196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175745_ok,t175746_ok,t175747_ok]
  decide +kernel
def t141195 : CertTree := (.advance 3 5 t175744)
theorem t141195_ok : checkTreeNode 11 72 11 [4,1,0,8,3,7,9,6,0,2] [] [] t141195 = true := by
  dsimp only [t141195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175744_ok]
  decide +kernel
def t141194 : CertTree := (.branch false t175740 [(3,t175741),(6,t175742),(8,t175743)])
theorem t141194_ok : checkTreeNode 11 72 11 [4,1,8,0,3,7,0,6,0,2] [] [] t141194 = true := by
  dsimp only [t141194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175740_ok,t175741_ok,t175742_ok,t175743_ok]
  decide +kernel
def t141193 : CertTree := (.advance 8 10 t175739)
theorem t141193_ok : checkTreeNode 11 72 11 [4,1,0,7,3,0,8,6,9,2] [] [] t141193 = true := by
  dsimp only [t141193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175739_ok]
  decide +kernel
def t141192 : CertTree := (.branch false t175736 [(2,t175737),(8,t175738)])
theorem t141192_ok : checkTreeNode 11 72 11 [4,1,0,7,3,9,8,6,0,2] [] [] t141192 = true := by
  dsimp only [t141192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175736_ok,t175737_ok,t175738_ok]
  decide +kernel
def t141191 : CertTree := (.advance 4 6 t175735)
theorem t141191_ok : checkTreeNode 11 72 11 [4,1,0,7,3,8,9,6,0,2] [] [] t141191 = true := by
  dsimp only [t141191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175735_ok]
  decide +kernel
def t141190 : CertTree := (.advance 8 10 t175734)
theorem t141190_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,10,6,9,2] [] [] t141190 = true := by
  dsimp only [t141190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175734_ok]
  decide +kernel
def t141189 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t141189_ok : checkTreeNode 11 72 11 [4,1,7,0,3,10,0,6,9,2] [] [] t141189 = true := by
  decide +kernel
def t141188 : CertTree := (.conflictDup 2 4 7 10)
theorem t141188_ok : checkTreeNode 11 72 11 [4,1,7,10,3,0,0,6,9,2] [] [] t141188 = true := by
  decide +kernel
def t141187 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t141187_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,0,6,9,2] [10] [] t141187 = true := by
  decide +kernel
def t141186 : CertTree := (.conflictDup 0 3 8 10)
theorem t141186_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,9,6,10,2] [] [] t141186 = true := by
  decide +kernel
def t141185 : CertTree := (.branch false t175731 [(3,t175732),(8,t175733)])
theorem t141185_ok : checkTreeNode 11 72 11 [4,1,7,0,3,10,9,6,0,2] [] [] t141185 = true := by
  dsimp only [t141185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175731_ok,t175732_ok,t175733_ok]
  decide +kernel
def t141184 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t141184_ok : checkTreeNode 11 72 11 [4,1,7,10,3,0,9,6,0,2] [] [] t141184 = true := by
  decide +kernel
def t141183 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141183_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,9,6,0,2] [10] [] t141183 = true := by
  decide +kernel
def t141182 : CertTree := (.branch false t175728 [(2,t175729),(3,t175730)])
theorem t141182_ok : checkTreeNode 11 72 11 [4,1,0,0,3,10,6,8,7,2] [] [] t141182 = true := by
  dsimp only [t141182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175728_ok,t175729_ok,t175730_ok]
  decide +kernel
def t141181 : CertTree := (.branch false t175725 [(2,t175726),(5,t175727)])
theorem t141181_ok : checkTreeNode 11 72 11 [4,1,0,10,3,0,6,8,7,2] [] [] t141181 = true := by
  dsimp only [t141181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175725_ok,t175726_ok,t175727_ok]
  decide +kernel
def t141180 : CertTree := (.conflictDup 0 3 7 9)
theorem t141180_ok : checkTreeNode 11 72 11 [4,1,10,0,3,0,6,8,7,2] [] [] t141180 = true := by
  decide +kernel
def t141179 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141179_ok : checkTreeNode 11 72 11 [4,1,0,0,3,0,6,8,7,2] [10] [] t141179 = true := by
  decide +kernel
def t141178 : CertTree := (.conflictDup 4 7 7 9)
theorem t141178_ok : checkTreeNode 11 72 11 [4,1,0,0,3,8,6,10,7,2] [] [] t141178 = true := by
  decide +kernel
def t141177 : CertTree := (.advance 4 6 t175724)
theorem t141177_ok : checkTreeNode 11 72 11 [4,1,0,10,3,8,6,0,7,2] [] [] t141177 = true := by
  dsimp only [t141177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175724_ok]
  decide +kernel
def t141176 : CertTree := (.conflictDup 1 3 4 6)
theorem t141176_ok : checkTreeNode 11 72 11 [4,1,10,0,3,8,6,0,7,2] [] [] t141176 = true := by
  decide +kernel
def t141175 : CertTree := (.dual 5 [(1,p 0xa90838b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t141175_ok : checkTreeNode 11 72 11 [4,1,0,0,3,8,6,0,7,2] [10] [] t141175 = true := by
  decide +kernel
def t141174 : CertTree := (.advance 3 5 t175723)
theorem t141174_ok : checkTreeNode 11 72 11 [4,1,0,8,3,0,6,10,7,2] [] [] t141174 = true := by
  dsimp only [t141174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175723_ok]
  decide +kernel
def t141173 : CertTree := (.advance 3 5 t175722)
theorem t141173_ok : checkTreeNode 11 72 11 [4,1,0,8,3,10,6,0,7,2] [] [] t141173 = true := by
  dsimp only [t141173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175722_ok]
  decide +kernel
def t141172 : CertTree := (.conflictDup 1 3 3 5)
theorem t141172_ok : checkTreeNode 11 72 11 [4,1,10,8,3,0,6,0,7,2] [] [] t141172 = true := by
  decide +kernel
def t141171 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t141171_ok : checkTreeNode 11 72 11 [4,1,0,8,3,0,6,0,7,2] [10] [] t141171 = true := by
  decide +kernel
def t141170 : CertTree := (.branch false t175719 [(2,t175720),(5,t175721)])
theorem t141170_ok : checkTreeNode 11 72 11 [4,1,0,9,3,0,6,7,8,2] [] [] t141170 = true := by
  dsimp only [t141170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175719_ok,t175720_ok,t175721_ok]
  decide +kernel
def t141169 : CertTree := (.conflictDup 3 5 8 10)
theorem t141169_ok : checkTreeNode 11 72 11 [4,1,0,9,3,8,6,7,10,2] [] [] t141169 = true := by
  decide +kernel
def t141168 : CertTree := (.conflictDup 0 4 4 8)
theorem t141168_ok : checkTreeNode 11 72 11 [4,1,10,9,3,8,6,7,0,2] [] [] t141168 = true := by
  decide +kernel
def t141167 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141167_ok : checkTreeNode 11 72 11 [4,1,0,9,3,8,6,7,0,2] [10] [] t141167 = true := by
  decide +kernel
def t141166 : CertTree := (.conflictDup 4 6 8 10)
theorem t141166_ok : checkTreeNode 11 72 11 [4,1,0,8,3,9,6,7,10,2] [] [] t141166 = true := by
  decide +kernel
def t141165 : CertTree := (.conflictDup 1 5 5 8)
theorem t141165_ok : checkTreeNode 11 72 11 [4,1,10,8,3,9,6,7,0,2] [] [] t141165 = true := by
  decide +kernel
def t141164 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141164_ok : checkTreeNode 11 72 11 [4,1,0,8,3,9,6,7,0,2] [10] [] t141164 = true := by
  decide +kernel
def t141163 : CertTree := (.branch false t175716 [(2,t175717),(8,t175718)])
theorem t141163_ok : checkTreeNode 11 72 11 [4,1,0,9,3,7,6,8,0,2] [] [] t141163 = true := by
  dsimp only [t141163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175716_ok,t175717_ok,t175718_ok]
  decide +kernel
def t141162 : CertTree := (.advance 3 5 t175715)
theorem t141162_ok : checkTreeNode 11 72 11 [4,1,0,8,3,7,6,9,0,2] [] [] t141162 = true := by
  dsimp only [t141162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175715_ok]
  decide +kernel
def t141161 : CertTree := (.advance 8 10 t175714)
theorem t141161_ok : checkTreeNode 11 72 11 [4,1,0,7,3,0,6,8,9,2] [] [] t141161 = true := by
  dsimp only [t141161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175714_ok]
  decide +kernel
def t141160 : CertTree := (.branch false t175711 [(2,t175712),(8,t175713)])
theorem t141160_ok : checkTreeNode 11 72 11 [4,1,0,7,3,9,6,8,0,2] [] [] t141160 = true := by
  dsimp only [t141160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175711_ok,t175712_ok,t175713_ok]
  decide +kernel
def t141159 : CertTree := (.advance 4 6 t175710)
theorem t141159_ok : checkTreeNode 11 72 11 [4,1,0,7,3,8,6,9,0,2] [] [] t141159 = true := by
  dsimp only [t141159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175710_ok]
  decide +kernel
def t141158 : CertTree := (.advance 8 10 t175709)
theorem t141158_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,6,10,9,2] [] [] t141158 = true := by
  dsimp only [t141158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175709_ok]
  decide +kernel
def t141157 : CertTree := (.advance 8 10 t175708)
theorem t141157_ok : checkTreeNode 11 72 11 [4,1,7,0,3,10,6,0,9,2] [] [] t141157 = true := by
  dsimp only [t141157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175708_ok]
  decide +kernel
def t141156 : CertTree := (.dual 10000 [(294,p 0x1529071e398a),(1471,p 0x1521071e398a),(588,p 0x29081e318a),(294,p 0x9420318c),(882,p 0x318c)] [])
theorem t141156_ok : checkTreeNode 11 72 11 [4,1,7,10,3,0,6,0,9,2] [] [] t141156 = true := by
  decide +kernel
def t141155 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t141155_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,6,0,9,2] [10] [] t141155 = true := by
  decide +kernel
def t141154 : CertTree := (.conflictDup 0 3 8 10)
theorem t141154_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,6,9,10,2] [] [] t141154 = true := by
  decide +kernel
def t141153 : CertTree := (.branch false t175705 [(3,t175706),(8,t175707)])
theorem t141153_ok : checkTreeNode 11 72 11 [4,1,7,0,3,10,6,9,0,2] [] [] t141153 = true := by
  dsimp only [t141153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175705_ok,t175706_ok,t175707_ok]
  decide +kernel
def t141152 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t141152_ok : checkTreeNode 11 72 11 [4,1,7,10,3,0,6,9,0,2] [] [] t141152 = true := by
  decide +kernel
def t141151 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141151_ok : checkTreeNode 11 72 11 [4,1,7,0,3,0,6,9,0,2] [10] [] t141151 = true := by
  decide +kernel
def t101845 : CertTree := (.branch false t141213 [(2,t141214),(3,t141215),(5,t141216)])
theorem t101845_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,8,6,7,2] [] [] t101845 = true := by
  dsimp only [t101845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141213_ok,t141214_ok,t141215_ok,t141216_ok]
  decide +kernel
def t101844 : CertTree := (.branch false t141209 [(2,t141210),(3,t141211),(6,t141212)])
theorem t101844_ok : checkTreeNode 11 72 10 [4,1,0,0,3,8,0,6,7,2] [] [] t101844 = true := by
  dsimp only [t101844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141209_ok,t141210_ok,t141211_ok,t141212_ok]
  decide +kernel
def t101843 : CertTree := (.branch false t141205 [(2,t141206),(5,t141207),(6,t141208)])
theorem t101843_ok : checkTreeNode 11 72 10 [4,1,0,8,3,0,0,6,7,2] [] [] t101843 = true := by
  dsimp only [t101843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141205_ok,t141206_ok,t141207_ok,t141208_ok]
  decide +kernel
def t101842 : CertTree := (.conflictDup 5 7 7 10)
theorem t101842_ok : checkTreeNode 11 72 10 [4,1,0,0,3,9,7,6,8,2] [] [] t101842 = true := by
  decide +kernel
def t101841 : CertTree := (.advance 8 10 t141204)
theorem t101841_ok : checkTreeNode 11 72 10 [4,1,0,9,3,0,7,6,8,2] [] [] t101841 = true := by
  dsimp only [t101841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141204_ok]
  decide +kernel
def t101840 : CertTree := (.conflictDup 1 3 8 10)
theorem t101840_ok : checkTreeNode 11 72 10 [4,1,9,0,3,0,7,6,8,2] [] [] t101840 = true := by
  decide +kernel
def t101839 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t101839_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,7,6,8,2] [9] [] t101839 = true := by
  decide +kernel
def t101838 : CertTree := (.conflictDup 4 6 8 10)
theorem t101838_ok : checkTreeNode 11 72 10 [4,1,0,0,3,8,7,6,9,2] [] [] t101838 = true := by
  decide +kernel
def t101837 : CertTree := (.branch false t141201 [(2,t141202),(8,t141203)])
theorem t101837_ok : checkTreeNode 11 72 10 [4,1,0,9,3,8,7,6,0,2] [] [] t101837 = true := by
  dsimp only [t101837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141201_ok,t141202_ok,t141203_ok]
  decide +kernel
def t101836 : CertTree := (.advance 1 3 t141200)
theorem t101836_ok : checkTreeNode 11 72 10 [4,1,9,0,3,8,7,6,0,2] [] [] t101836 = true := by
  dsimp only [t101836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141200_ok]
  decide +kernel
def t101835 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101835_ok : checkTreeNode 11 72 10 [4,1,0,0,3,8,7,6,0,2] [9] [] t101835 = true := by
  decide +kernel
def t101834 : CertTree := (.conflictDup 3 5 8 10)
theorem t101834_ok : checkTreeNode 11 72 10 [4,1,0,8,3,0,7,6,9,2] [] [] t101834 = true := by
  decide +kernel
def t101833 : CertTree := (.branch false t141197 [(2,t141198),(8,t141199)])
theorem t101833_ok : checkTreeNode 11 72 10 [4,1,0,8,3,9,7,6,0,2] [] [] t101833 = true := by
  dsimp only [t101833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141197_ok,t141198_ok,t141199_ok]
  decide +kernel
def t101832 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t101832_ok : checkTreeNode 11 72 10 [4,1,9,8,3,0,7,6,0,2] [] [] t101832 = true := by
  decide +kernel
def t101831 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101831_ok : checkTreeNode 11 72 10 [4,1,0,8,3,0,7,6,0,2] [9] [] t101831 = true := by
  decide +kernel
def t101830 : CertTree := (.conflictDup 5 7 7 9)
theorem t101830_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,8,6,9,2] [] [] t101830 = true := by
  decide +kernel
def t101829 : CertTree := (.advance 4 6 t141196)
theorem t101829_ok : checkTreeNode 11 72 10 [4,1,0,9,3,7,8,6,0,2] [] [] t101829 = true := by
  dsimp only [t101829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141196_ok]
  decide +kernel
def t101828 : CertTree := (.conflictDup 0 3 6 8)
theorem t101828_ok : checkTreeNode 11 72 10 [4,1,9,0,3,7,8,6,0,2] [] [] t101828 = true := by
  decide +kernel
def t101827 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101827_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,8,6,0,2] [9] [] t101827 = true := by
  decide +kernel
def t101826 : CertTree := (.conflictDup 3 5 8 10)
theorem t101826_ok : checkTreeNode 11 72 10 [4,1,0,8,3,7,0,6,9,2] [] [] t101826 = true := by
  decide +kernel
def t101825 : CertTree := (.advance 4 6 t141195)
theorem t101825_ok : checkTreeNode 11 72 10 [4,1,0,8,3,7,9,6,0,2] [] [] t101825 = true := by
  dsimp only [t101825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141195_ok]
  decide +kernel
def t101824 : CertTree := (.conflictDup 1 3 4 6)
theorem t101824_ok : checkTreeNode 11 72 10 [4,1,9,8,3,7,0,6,0,2] [] [] t101824 = true := by
  decide +kernel
def t101823 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101823_ok : checkTreeNode 11 72 10 [4,1,0,8,3,7,0,6,0,2] [9] [] t101823 = true := by
  decide +kernel
def t101822 : CertTree := (.advance 4 6 t141194)
theorem t101822_ok : checkTreeNode 11 72 10 [4,1,8,0,3,7,0,6,0,2] [] [] t101822 = true := by
  dsimp only [t101822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141194_ok]
  decide +kernel
def t101821 : CertTree := (.advance 3 5 t141193)
theorem t101821_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,8,6,9,2] [] [] t101821 = true := by
  dsimp only [t101821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141193_ok]
  decide +kernel
def t101820 : CertTree := (.advance 3 5 t141192)
theorem t101820_ok : checkTreeNode 11 72 10 [4,1,0,7,3,9,8,6,0,2] [] [] t101820 = true := by
  dsimp only [t101820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141192_ok]
  decide +kernel
def t101819 : CertTree := (.conflictDup 0 3 6 8)
theorem t101819_ok : checkTreeNode 11 72 10 [4,1,9,7,3,0,8,6,0,2] [] [] t101819 = true := by
  decide +kernel
def t101818 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101818_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,8,6,0,2] [9] [] t101818 = true := by
  decide +kernel
def t101817 : CertTree := (.conflictDup 4 6 8 10)
theorem t101817_ok : checkTreeNode 11 72 10 [4,1,0,7,3,8,0,6,9,2] [] [] t101817 = true := by
  decide +kernel
def t101816 : CertTree := (.advance 3 5 t141191)
theorem t101816_ok : checkTreeNode 11 72 10 [4,1,0,7,3,8,9,6,0,2] [] [] t101816 = true := by
  dsimp only [t101816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141191_ok]
  decide +kernel
def t101815 : CertTree := (.conflictDup 1 3 3 5)
theorem t101815_ok : checkTreeNode 11 72 10 [4,1,9,7,3,8,0,6,0,2] [] [] t101815 = true := by
  decide +kernel
def t101814 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101814_ok : checkTreeNode 11 72 10 [4,1,0,7,3,8,0,6,0,2] [9] [] t101814 = true := by
  decide +kernel
def t101813 : CertTree := (.branch false t141187 [(3,t141188),(5,t141189),(6,t141190)])
theorem t101813_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,0,6,9,2] [] [] t101813 = true := by
  dsimp only [t101813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141187_ok,t141188_ok,t141189_ok,t141190_ok]
  decide +kernel
def t101812 : CertTree := (.branch false t141183 [(3,t141184),(5,t141185),(8,t141186)])
theorem t101812_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,9,6,0,2] [] [] t101812 = true := by
  dsimp only [t101812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141183_ok,t141184_ok,t141185_ok,t141186_ok]
  decide +kernel
def t101811 : CertTree := (.conflictDup 0 3 4 6)
theorem t101811_ok : checkTreeNode 11 72 10 [4,1,7,0,3,9,0,6,0,2] [] [] t101811 = true := by
  decide +kernel
def t101810 : CertTree := (.conflictDup 0 3 3 5)
theorem t101810_ok : checkTreeNode 11 72 10 [4,1,7,9,3,0,0,6,0,2] [] [] t101810 = true := by
  decide +kernel
def t101809 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101809_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,0,6,0,2] [9] [] t101809 = true := by
  decide +kernel
def t101808 : CertTree := (.branch false t141179 [(2,t141180),(3,t141181),(5,t141182)])
theorem t101808_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,6,8,7,2] [] [] t101808 = true := by
  dsimp only [t101808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141179_ok,t141180_ok,t141181_ok,t141182_ok]
  decide +kernel
def t101807 : CertTree := (.branch false t141175 [(2,t141176),(3,t141177),(7,t141178)])
theorem t101807_ok : checkTreeNode 11 72 10 [4,1,0,0,3,8,6,0,7,2] [] [] t101807 = true := by
  dsimp only [t101807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141175_ok,t141176_ok,t141177_ok,t141178_ok]
  decide +kernel
def t101806 : CertTree := (.branch false t141171 [(2,t141172),(5,t141173),(7,t141174)])
theorem t101806_ok : checkTreeNode 11 72 10 [4,1,0,8,3,0,6,0,7,2] [] [] t101806 = true := by
  dsimp only [t101806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141171_ok,t141172_ok,t141173_ok,t141174_ok]
  decide +kernel
def t101805 : CertTree := (.conflictDup 5 7 7 9)
theorem t101805_ok : checkTreeNode 11 72 10 [4,1,0,0,3,9,6,7,8,2] [] [] t101805 = true := by
  decide +kernel
def t101804 : CertTree := (.advance 8 10 t141170)
theorem t101804_ok : checkTreeNode 11 72 10 [4,1,0,9,3,0,6,7,8,2] [] [] t101804 = true := by
  dsimp only [t101804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141170_ok]
  decide +kernel
def t101803 : CertTree := (.conflictDup 1 3 8 10)
theorem t101803_ok : checkTreeNode 11 72 10 [4,1,9,0,3,0,6,7,8,2] [] [] t101803 = true := by
  decide +kernel
def t101802 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t101802_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,6,7,8,2] [9] [] t101802 = true := by
  decide +kernel
def t101801 : CertTree := (.conflictDup 4 6 8 10)
theorem t101801_ok : checkTreeNode 11 72 10 [4,1,0,0,3,8,6,7,9,2] [] [] t101801 = true := by
  decide +kernel
def t101800 : CertTree := (.branch false t141167 [(2,t141168),(8,t141169)])
theorem t101800_ok : checkTreeNode 11 72 10 [4,1,0,9,3,8,6,7,0,2] [] [] t101800 = true := by
  dsimp only [t101800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141167_ok,t141168_ok,t141169_ok]
  decide +kernel
def t101799 : CertTree := (.conflictDup 0 3 5 7)
theorem t101799_ok : checkTreeNode 11 72 10 [4,1,9,0,3,8,6,7,0,2] [] [] t101799 = true := by
  decide +kernel
def t101798 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101798_ok : checkTreeNode 11 72 10 [4,1,0,0,3,8,6,7,0,2] [9] [] t101798 = true := by
  decide +kernel
def t101797 : CertTree := (.conflictDup 3 5 8 10)
theorem t101797_ok : checkTreeNode 11 72 10 [4,1,0,8,3,0,6,7,9,2] [] [] t101797 = true := by
  decide +kernel
def t101796 : CertTree := (.branch false t141164 [(2,t141165),(8,t141166)])
theorem t101796_ok : checkTreeNode 11 72 10 [4,1,0,8,3,9,6,7,0,2] [] [] t101796 = true := by
  dsimp only [t101796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141164_ok,t141165_ok,t141166_ok]
  decide +kernel
def t101795 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t101795_ok : checkTreeNode 11 72 10 [4,1,9,8,3,0,6,7,0,2] [] [] t101795 = true := by
  decide +kernel
def t101794 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101794_ok : checkTreeNode 11 72 10 [4,1,0,8,3,0,6,7,0,2] [9] [] t101794 = true := by
  decide +kernel
def t101793 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t101793_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,6,8,9,2] [] [] t101793 = true := by
  decide +kernel
def t101792 : CertTree := (.advance 4 6 t141163)
theorem t101792_ok : checkTreeNode 11 72 10 [4,1,0,9,3,7,6,8,0,2] [] [] t101792 = true := by
  dsimp only [t101792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141163_ok]
  decide +kernel
def t101791 : CertTree := (.conflictDup 0 3 6 8)
theorem t101791_ok : checkTreeNode 11 72 10 [4,1,9,0,3,7,6,8,0,2] [] [] t101791 = true := by
  decide +kernel
def t101790 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101790_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,6,8,0,2] [9] [] t101790 = true := by
  decide +kernel
def t101789 : CertTree := (.conflictDup 3 5 8 10)
theorem t101789_ok : checkTreeNode 11 72 10 [4,1,0,8,3,7,6,0,9,2] [] [] t101789 = true := by
  decide +kernel
def t101788 : CertTree := (.advance 4 6 t141162)
theorem t101788_ok : checkTreeNode 11 72 10 [4,1,0,8,3,7,6,9,0,2] [] [] t101788 = true := by
  dsimp only [t101788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141162_ok]
  decide +kernel
def t101787 : CertTree := (.conflictDup 1 3 4 6)
theorem t101787_ok : checkTreeNode 11 72 10 [4,1,9,8,3,7,6,0,0,2] [] [] t101787 = true := by
  decide +kernel
def t101786 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t101786_ok : checkTreeNode 11 72 10 [4,1,0,8,3,7,6,0,0,2] [9] [] t101786 = true := by
  decide +kernel
def t101785 : CertTree := (.advance 3 5 t141161)
theorem t101785_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,6,8,9,2] [] [] t101785 = true := by
  dsimp only [t101785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141161_ok]
  decide +kernel
def t101784 : CertTree := (.advance 3 5 t141160)
theorem t101784_ok : checkTreeNode 11 72 10 [4,1,0,7,3,9,6,8,0,2] [] [] t101784 = true := by
  dsimp only [t101784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141160_ok]
  decide +kernel
def t101783 : CertTree := (.conflictDup 0 3 6 8)
theorem t101783_ok : checkTreeNode 11 72 10 [4,1,9,7,3,0,6,8,0,2] [] [] t101783 = true := by
  decide +kernel
def t101782 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101782_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,6,8,0,2] [9] [] t101782 = true := by
  decide +kernel
def t101781 : CertTree := (.conflictDup 4 6 8 10)
theorem t101781_ok : checkTreeNode 11 72 10 [4,1,0,7,3,8,6,0,9,2] [] [] t101781 = true := by
  decide +kernel
def t101780 : CertTree := (.advance 3 5 t141159)
theorem t101780_ok : checkTreeNode 11 72 10 [4,1,0,7,3,8,6,9,0,2] [] [] t101780 = true := by
  dsimp only [t101780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141159_ok]
  decide +kernel
def t101779 : CertTree := (.conflictDup 0 3 5 7)
theorem t101779_ok : checkTreeNode 11 72 10 [4,1,9,7,3,8,6,0,0,2] [] [] t101779 = true := by
  decide +kernel
def t101778 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t101778_ok : checkTreeNode 11 72 10 [4,1,0,7,3,8,6,0,0,2] [9] [] t101778 = true := by
  decide +kernel
def t101777 : CertTree := (.branch false t141155 [(3,t141156),(5,t141157),(7,t141158)])
theorem t101777_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,6,0,9,2] [] [] t101777 = true := by
  dsimp only [t101777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141155_ok,t141156_ok,t141157_ok,t141158_ok]
  decide +kernel
def t101776 : CertTree := (.branch false t141151 [(3,t141152),(5,t141153),(8,t141154)])
theorem t101776_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,6,9,0,2] [] [] t101776 = true := by
  dsimp only [t101776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141151_ok,t141152_ok,t141153_ok,t141154_ok]
  decide +kernel
def t101775 : CertTree := (.conflictDup 0 3 4 6)
theorem t101775_ok : checkTreeNode 11 72 10 [4,1,7,0,3,9,6,0,0,2] [] [] t101775 = true := by
  decide +kernel
def t101774 : CertTree := (.conflictDup 0 3 3 5)
theorem t101774_ok : checkTreeNode 11 72 10 [4,1,7,9,3,0,6,0,0,2] [] [] t101774 = true := by
  decide +kernel
def t101773 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101773_ok : checkTreeNode 11 72 10 [4,1,7,0,3,0,6,0,0,2] [9] [] t101773 = true := by
  decide +kernel
def t62892 : CertTree := (.advance 8 10 t101845)
theorem t62892_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,8,6,7,2] [] [] t62892 = true := by
  dsimp only [t62892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101845_ok]
  decide +kernel
def t62891 : CertTree := (.advance 8 10 t101844)
theorem t62891_ok : checkTreeNode 11 72 9 [4,1,0,0,3,8,0,6,7,2] [] [] t62891 = true := by
  dsimp only [t62891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101844_ok]
  decide +kernel
def t62890 : CertTree := (.advance 8 10 t101843)
theorem t62890_ok : checkTreeNode 11 72 9 [4,1,0,8,3,0,0,6,7,2] [] [] t62890 = true := by
  dsimp only [t62890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101843_ok]
  decide +kernel
def t62889 : CertTree := (.conflictDup 1 3 8 10)
theorem t62889_ok : checkTreeNode 11 72 9 [4,1,8,0,3,0,0,6,7,2] [] [] t62889 = true := by
  decide +kernel
def t62888 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t62888_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,0,6,7,2] [8] [] t62888 = true := by
  decide +kernel
def t62887 : CertTree := (.branch false t101839 [(2,t101840),(3,t101841),(5,t101842)])
theorem t62887_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,7,6,8,2] [] [] t62887 = true := by
  dsimp only [t62887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101839_ok,t101840_ok,t101841_ok,t101842_ok]
  decide +kernel
def t62886 : CertTree := (.branch false t101835 [(2,t101836),(3,t101837),(8,t101838)])
theorem t62886_ok : checkTreeNode 11 72 9 [4,1,0,0,3,8,7,6,0,2] [] [] t62886 = true := by
  dsimp only [t62886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101835_ok,t101836_ok,t101837_ok,t101838_ok]
  decide +kernel
def t62885 : CertTree := (.branch false t101831 [(2,t101832),(5,t101833),(8,t101834)])
theorem t62885_ok : checkTreeNode 11 72 9 [4,1,0,8,3,0,7,6,0,2] [] [] t62885 = true := by
  dsimp only [t62885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101831_ok,t101832_ok,t101833_ok,t101834_ok]
  decide +kernel
def t62884 : CertTree := (.conflictDup 0 3 6 8)
theorem t62884_ok : checkTreeNode 11 72 9 [4,1,8,0,3,0,7,6,0,2] [] [] t62884 = true := by
  decide +kernel
def t62883 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62883_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,7,6,0,2] [8] [] t62883 = true := by
  decide +kernel
def t62882 : CertTree := (.conflictDup 4 6 8 10)
theorem t62882_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,0,6,8,2] [] [] t62882 = true := by
  decide +kernel
def t62881 : CertTree := (.branch false t101827 [(2,t101828),(3,t101829),(8,t101830)])
theorem t62881_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,8,6,0,2] [] [] t62881 = true := by
  dsimp only [t62881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101827_ok,t101828_ok,t101829_ok,t101830_ok]
  decide +kernel
def t62880 : CertTree := (.branch false t101823 [(2,t101824),(6,t101825),(8,t101826)])
theorem t62880_ok : checkTreeNode 11 72 9 [4,1,0,8,3,7,0,6,0,2] [] [] t62880 = true := by
  dsimp only [t62880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101823_ok,t101824_ok,t101825_ok,t101826_ok]
  decide +kernel
def t62879 : CertTree := (.advance 1 3 t101822)
theorem t62879_ok : checkTreeNode 11 72 9 [4,1,8,0,3,7,0,6,0,2] [] [] t62879 = true := by
  dsimp only [t62879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101822_ok]
  decide +kernel
def t62878 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t62878_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,0,6,0,2] [8] [] t62878 = true := by
  decide +kernel
def t62877 : CertTree := (.conflictDup 3 5 8 10)
theorem t62877_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,0,6,8,2] [] [] t62877 = true := by
  decide +kernel
def t62876 : CertTree := (.branch false t101818 [(2,t101819),(5,t101820),(8,t101821)])
theorem t62876_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,8,6,0,2] [] [] t62876 = true := by
  dsimp only [t62876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101818_ok,t101819_ok,t101820_ok,t101821_ok]
  decide +kernel
def t62875 : CertTree := (.branch false t101814 [(2,t101815),(6,t101816),(8,t101817)])
theorem t62875_ok : checkTreeNode 11 72 9 [4,1,0,7,3,8,0,6,0,2] [] [] t62875 = true := by
  dsimp only [t62875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101814_ok,t101815_ok,t101816_ok,t101817_ok]
  decide +kernel
def t62874 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t62874_ok : checkTreeNode 11 72 9 [4,1,8,7,3,0,0,6,0,2] [] [] t62874 = true := by
  decide +kernel
def t62873 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t62873_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,0,6,0,2] [8] [] t62873 = true := by
  decide +kernel
def t62872 : CertTree := (.branch false t101809 [(3,t101810),(5,t101811),(6,t101812),(8,t101813)])
theorem t62872_ok : checkTreeNode 11 72 9 [4,1,7,0,3,0,0,6,0,2] [] [] t62872 = true := by
  dsimp only [t62872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101809_ok,t101810_ok,t101811_ok,t101812_ok,t101813_ok]
  decide +kernel
def t62871 : CertTree := (.advance 8 10 t101808)
theorem t62871_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,6,8,7,2] [] [] t62871 = true := by
  dsimp only [t62871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101808_ok]
  decide +kernel
def t62870 : CertTree := (.advance 8 10 t101807)
theorem t62870_ok : checkTreeNode 11 72 9 [4,1,0,0,3,8,6,0,7,2] [] [] t62870 = true := by
  dsimp only [t62870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101807_ok]
  decide +kernel
def t62869 : CertTree := (.advance 8 10 t101806)
theorem t62869_ok : checkTreeNode 11 72 9 [4,1,0,8,3,0,6,0,7,2] [] [] t62869 = true := by
  dsimp only [t62869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101806_ok]
  decide +kernel
def t62868 : CertTree := (.conflictDup 1 3 8 10)
theorem t62868_ok : checkTreeNode 11 72 9 [4,1,8,0,3,0,6,0,7,2] [] [] t62868 = true := by
  decide +kernel
def t62867 : CertTree := (.dual 50 [(3,p 0x54a41c990628f2c518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0x54841c78e628b1c318818c2),(1,p 0x842078c628b1c318818c2)] [])
theorem t62867_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,6,0,7,2] [8] [] t62867 = true := by
  decide +kernel
def t62866 : CertTree := (.branch false t101802 [(2,t101803),(3,t101804),(5,t101805)])
theorem t62866_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,6,7,8,2] [] [] t62866 = true := by
  dsimp only [t62866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101802_ok,t101803_ok,t101804_ok,t101805_ok]
  decide +kernel
def t62865 : CertTree := (.branch false t101798 [(2,t101799),(3,t101800),(8,t101801)])
theorem t62865_ok : checkTreeNode 11 72 9 [4,1,0,0,3,8,6,7,0,2] [] [] t62865 = true := by
  dsimp only [t62865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101798_ok,t101799_ok,t101800_ok,t101801_ok]
  decide +kernel
def t62864 : CertTree := (.branch false t101794 [(2,t101795),(5,t101796),(8,t101797)])
theorem t62864_ok : checkTreeNode 11 72 9 [4,1,0,8,3,0,6,7,0,2] [] [] t62864 = true := by
  dsimp only [t62864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101794_ok,t101795_ok,t101796_ok,t101797_ok]
  decide +kernel
def t62863 : CertTree := (.conflictDup 0 3 6 8)
theorem t62863_ok : checkTreeNode 11 72 9 [4,1,8,0,3,0,6,7,0,2] [] [] t62863 = true := by
  decide +kernel
def t62862 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62862_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,6,7,0,2] [8] [] t62862 = true := by
  decide +kernel
def t62861 : CertTree := (.conflictDup 4 6 8 10)
theorem t62861_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,6,0,8,2] [] [] t62861 = true := by
  decide +kernel
def t62860 : CertTree := (.branch false t101790 [(2,t101791),(3,t101792),(8,t101793)])
theorem t62860_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,6,8,0,2] [] [] t62860 = true := by
  dsimp only [t62860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101790_ok,t101791_ok,t101792_ok,t101793_ok]
  decide +kernel
def t62859 : CertTree := (.branch false t101786 [(2,t101787),(7,t101788),(8,t101789)])
theorem t62859_ok : checkTreeNode 11 72 9 [4,1,0,8,3,7,6,0,0,2] [] [] t62859 = true := by
  dsimp only [t62859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101786_ok,t101787_ok,t101788_ok,t101789_ok]
  decide +kernel
def t62858 : CertTree := (.conflictDup 0 3 5 7)
theorem t62858_ok : checkTreeNode 11 72 9 [4,1,8,0,3,7,6,0,0,2] [] [] t62858 = true := by
  decide +kernel
def t62857 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t62857_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,6,0,0,2] [8] [] t62857 = true := by
  decide +kernel
def t62856 : CertTree := (.conflictDup 3 5 8 10)
theorem t62856_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,6,0,8,2] [] [] t62856 = true := by
  decide +kernel
def t62855 : CertTree := (.branch false t101782 [(2,t101783),(5,t101784),(8,t101785)])
theorem t62855_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,6,8,0,2] [] [] t62855 = true := by
  dsimp only [t62855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101782_ok,t101783_ok,t101784_ok,t101785_ok]
  decide +kernel
def t62854 : CertTree := (.branch false t101778 [(2,t101779),(7,t101780),(8,t101781)])
theorem t62854_ok : checkTreeNode 11 72 9 [4,1,0,7,3,8,6,0,0,2] [] [] t62854 = true := by
  dsimp only [t62854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101778_ok,t101779_ok,t101780_ok,t101781_ok]
  decide +kernel
def t62853 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143188),(834,p 0xaaa420e3c73143188),(833,p 0x548420318c)] [])
theorem t62853_ok : checkTreeNode 11 72 9 [4,1,8,7,3,0,6,0,0,2] [] [] t62853 = true := by
  decide +kernel
def t62852 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62852_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,6,0,0,2] [8] [] t62852 = true := by
  decide +kernel
def t62851 : CertTree := (.branch false t101773 [(3,t101774),(5,t101775),(7,t101776),(8,t101777)])
theorem t62851_ok : checkTreeNode 11 72 9 [4,1,7,0,3,0,6,0,0,2] [] [] t62851 = true := by
  dsimp only [t62851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101773_ok,t101774_ok,t101775_ok,t101776_ok,t101777_ok]
  decide +kernel
def t32087 : CertTree := (.branch false t62888 [(2,t62889),(3,t62890),(5,t62891),(6,t62892)])
theorem t32087_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,6,7,2] [] [] t32087 = true := by
  dsimp only [t32087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62888_ok,t62889_ok,t62890_ok,t62891_ok,t62892_ok]
  decide +kernel
def t32086 : CertTree := (.branch false t62883 [(2,t62884),(3,t62885),(5,t62886),(8,t62887)])
theorem t32086_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,7,6,0,2] [] [] t32086 = true := by
  dsimp only [t32086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62883_ok,t62884_ok,t62885_ok,t62886_ok,t62887_ok]
  decide +kernel
def t32085 : CertTree := (.branch false t62878 [(2,t62879),(3,t62880),(6,t62881),(8,t62882)])
theorem t32085_ok : checkTreeNode 11 72 8 [4,1,0,0,3,7,0,6,0,2] [] [] t32085 = true := by
  dsimp only [t32085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62878_ok,t62879_ok,t62880_ok,t62881_ok,t62882_ok]
  decide +kernel
def t32084 : CertTree := (.branch false t62873 [(2,t62874),(5,t62875),(6,t62876),(8,t62877)])
theorem t32084_ok : checkTreeNode 11 72 8 [4,1,0,7,3,0,0,6,0,2] [] [] t32084 = true := by
  dsimp only [t32084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62873_ok,t62874_ok,t62875_ok,t62876_ok,t62877_ok]
  decide +kernel
def t32083 : CertTree := (.advance 1 3 t62872)
theorem t32083_ok : checkTreeNode 11 72 8 [4,1,7,0,3,0,0,6,0,2] [] [] t32083 = true := by
  dsimp only [t32083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62872_ok]
  decide +kernel
def t32082 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t32082_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,6,0,2] [7] [] t32082 = true := by
  decide +kernel
def t32081 : CertTree := (.branch false t62867 [(2,t62868),(3,t62869),(5,t62870),(7,t62871)])
theorem t32081_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,6,0,7,2] [] [] t32081 = true := by
  dsimp only [t32081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62867_ok,t62868_ok,t62869_ok,t62870_ok,t62871_ok]
  decide +kernel
def t32080 : CertTree := (.branch false t62862 [(2,t62863),(3,t62864),(5,t62865),(8,t62866)])
theorem t32080_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,6,7,0,2] [] [] t32080 = true := by
  dsimp only [t32080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62862_ok,t62863_ok,t62864_ok,t62865_ok,t62866_ok]
  decide +kernel
def t32079 : CertTree := (.branch false t62857 [(2,t62858),(3,t62859),(7,t62860),(8,t62861)])
theorem t32079_ok : checkTreeNode 11 72 8 [4,1,0,0,3,7,6,0,0,2] [] [] t32079 = true := by
  dsimp only [t32079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62857_ok,t62858_ok,t62859_ok,t62860_ok,t62861_ok]
  decide +kernel
def t32078 : CertTree := (.branch false t62852 [(2,t62853),(5,t62854),(7,t62855),(8,t62856)])
theorem t32078_ok : checkTreeNode 11 72 8 [4,1,0,7,3,0,6,0,0,2] [] [] t32078 = true := by
  dsimp only [t32078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62852_ok,t62853_ok,t62854_ok,t62855_ok,t62856_ok]
  decide +kernel
def t32077 : CertTree := (.advance 1 3 t62851)
theorem t32077_ok : checkTreeNode 11 72 8 [4,1,7,0,3,0,6,0,0,2] [] [] t32077 = true := by
  dsimp only [t32077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62851_ok]
  decide +kernel
def t32076 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t32076_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,6,0,0,2] [7] [] t32076 = true := by
  decide +kernel
def t13485 : CertTree := (.branch false t32082 [(2,t32083),(3,t32084),(5,t32085),(6,t32086),(8,t32087)])
theorem t13485_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,6,0,2] [] [] t13485 = true := by
  dsimp only [t13485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32082_ok,t32083_ok,t32084_ok,t32085_ok,t32086_ok,t32087_ok]
  decide +kernel
def t13484 : CertTree := (.branch false t32076 [(2,t32077),(3,t32078),(5,t32079),(7,t32080),(8,t32081)])
theorem t13484_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,6,0,0,2] [] [] t13484 = true := by
  dsimp only [t13484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32076_ok,t32077_ok,t32078_ok,t32079_ok,t32080_ok,t32081_ok]
  decide +kernel
end Pure11L72
