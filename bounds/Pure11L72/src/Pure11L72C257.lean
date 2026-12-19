import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t217854 : CertTree := (.conflictDup 4 6 7 10)
theorem t217854_ok : checkTreeNode 11 72 14 [4,6,1,0,9,12,2,13,5,3] [] [] t217854 = true := by
  decide +kernel
def t217853 : CertTree := (.conflictDup 2 4 5 7)
theorem t217853_ok : checkTreeNode 11 72 14 [4,6,1,13,9,12,2,0,5,3] [] [] t217853 = true := by
  decide +kernel
def t217852 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t217852_ok : checkTreeNode 11 72 14 [4,6,1,0,9,12,2,0,5,3] [13] [] t217852 = true := by
  decide +kernel
def t217851 : CertTree := (.conflictDup 4 6 7 9)
theorem t217851_ok : checkTreeNode 11 72 14 [4,5,1,0,7,13,2,12,8,3] [] [] t217851 = true := by
  decide +kernel
def t217850 : CertTree := (.conflictDup 0 4 7 10)
theorem t217850_ok : checkTreeNode 11 72 14 [4,5,1,13,7,0,2,12,8,3] [] [] t217850 = true := by
  decide +kernel
def t217849 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217849_ok : checkTreeNode 11 72 14 [4,5,1,0,7,0,2,12,8,3] [13] [] t217849 = true := by
  decide +kernel
def t217848 : CertTree := (.conflictDup 4 7 7 9)
theorem t217848_ok : checkTreeNode 11 72 14 [4,5,1,0,7,12,2,13,8,3] [] [] t217848 = true := by
  decide +kernel
def t217847 : CertTree := (.conflictDup 2 4 5 7)
theorem t217847_ok : checkTreeNode 11 72 14 [4,5,1,13,7,12,2,0,8,3] [] [] t217847 = true := by
  decide +kernel
def t217846 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t217846_ok : checkTreeNode 11 72 14 [4,5,1,0,7,12,2,0,8,3] [13] [] t217846 = true := by
  decide +kernel
def t203473 : CertTree := (.dual 2 [(1,p 0x1cc6122106)] [])
theorem t203473_ok : checkTreeNode 11 72 13 [4,6,1,0,9,0,2,12,5,3] [] [] t203473 = true := by
  decide +kernel
def t203472 : CertTree := (.branch false t217852 [(3,t217853),(7,t217854)])
theorem t203472_ok : checkTreeNode 11 72 13 [4,6,1,0,9,12,2,0,5,3] [] [] t203472 = true := by
  dsimp only [t203472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217852_ok,t217853_ok,t217854_ok]
  decide +kernel
def t203471 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t203471_ok : checkTreeNode 11 72 13 [4,6,1,12,9,0,2,0,5,3] [] [] t203471 = true := by
  decide +kernel
def t203470 : CertTree := (.dual 10000 [(294,p 0x2a520e3c731458a41852082102),(1471,p 0x1521071e398a2c420c2104),(588,p 0x29081e318a24420c2104),(294,p 0x1284063182108),(882,p 0x318c)] [])
theorem t203470_ok : checkTreeNode 11 72 13 [4,6,1,0,9,0,2,0,5,3] [12] [] t203470 = true := by
  decide +kernel
def t203469 : CertTree := (.branch false t217849 [(3,t217850),(5,t217851)])
theorem t203469_ok : checkTreeNode 11 72 13 [4,5,1,0,7,0,2,12,8,3] [] [] t203469 = true := by
  dsimp only [t203469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217849_ok,t217850_ok,t217851_ok]
  decide +kernel
def t203468 : CertTree := (.branch false t217846 [(3,t217847),(7,t217848)])
theorem t203468_ok : checkTreeNode 11 72 13 [4,5,1,0,7,12,2,0,8,3] [] [] t203468 = true := by
  dsimp only [t203468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217846_ok,t217847_ok,t217848_ok]
  decide +kernel
def t203467 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t203467_ok : checkTreeNode 11 72 13 [4,5,1,12,7,0,2,0,8,3] [] [] t203467 = true := by
  decide +kernel
def t203466 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t203466_ok : checkTreeNode 11 72 13 [4,5,1,0,7,0,2,0,8,3] [12] [] t203466 = true := by
  decide +kernel
def t177427 : CertTree := (.conflictDup 0 2 6 8)
theorem t177427_ok : checkTreeNode 11 72 12 [5,8,1,0,0,4,2,11,7,3] [] [] t177427 = true := by
  decide +kernel
def t177426 : CertTree := (.dual 2 [(1,p 0x112107122106)] [])
theorem t177426_ok : checkTreeNode 11 72 12 [5,8,1,0,11,4,2,0,7,3] [] [] t177426 = true := by
  decide +kernel
def t177425 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t177425_ok : checkTreeNode 11 72 12 [5,8,1,11,0,4,2,0,7,3] [] [] t177425 = true := by
  decide +kernel
def t177424 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177424_ok : checkTreeNode 11 72 12 [5,8,1,0,0,4,2,0,7,3] [11] [] t177424 = true := by
  decide +kernel
def t177423 : CertTree := (.branch false t203470 [(3,t203471),(5,t203472),(7,t203473)])
theorem t177423_ok : checkTreeNode 11 72 12 [4,6,1,0,9,0,2,0,5,3] [] [] t177423 = true := by
  dsimp only [t177423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203470_ok,t203471_ok,t203472_ok,t203473_ok]
  decide +kernel
def t177422 : CertTree := (.branch false t203466 [(3,t203467),(5,t203468),(7,t203469)])
theorem t177422_ok : checkTreeNode 11 72 12 [4,5,1,0,7,0,2,0,8,3] [] [] t177422 = true := by
  dsimp only [t177422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203466_ok,t203467_ok,t203468_ok,t203469_ok]
  decide +kernel
def t143137 : CertTree := (.branch false t177424 [(3,t177425),(4,t177426),(7,t177427)])
theorem t143137_ok : checkTreeNode 11 72 11 [5,8,1,0,0,4,2,0,7,3] [] [] t143137 = true := by
  dsimp only [t143137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177424_ok,t177425_ok,t177426_ok,t177427_ok]
  decide +kernel
def t143136 : CertTree := (.conflictDup 0 2 6 8)
theorem t143136_ok : checkTreeNode 11 72 11 [5,7,1,0,4,0,2,10,6,3] [] [] t143136 = true := by
  decide +kernel
def t143135 : CertTree := (.conflictDup 0 2 5 7)
theorem t143135_ok : checkTreeNode 11 72 11 [5,7,1,0,4,10,2,0,6,3] [] [] t143135 = true := by
  decide +kernel
def t143134 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t143134_ok : checkTreeNode 11 72 11 [5,7,1,10,4,0,2,0,6,3] [] [] t143134 = true := by
  decide +kernel
def t143133 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143133_ok : checkTreeNode 11 72 11 [5,7,1,0,4,0,2,0,6,3] [10] [] t143133 = true := by
  decide +kernel
def t143132 : CertTree := (.conflictDup 4 7 7 9)
theorem t143132_ok : checkTreeNode 11 72 11 [4,0,1,0,6,7,2,10,5,3] [] [] t143132 = true := by
  decide +kernel
def t143131 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143131_ok : checkTreeNode 11 72 11 [4,0,1,10,6,7,2,0,5,3] [] [] t143131 = true := by
  decide +kernel
def t143130 : CertTree := (.conflictDup 0 3 4 7)
theorem t143130_ok : checkTreeNode 11 72 11 [4,10,1,0,6,7,2,0,5,3] [] [] t143130 = true := by
  decide +kernel
def t143129 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143129_ok : checkTreeNode 11 72 11 [4,0,1,0,6,7,2,0,5,3] [10] [] t143129 = true := by
  decide +kernel
def t143128 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143128_ok : checkTreeNode 11 72 11 [4,0,1,6,0,9,2,10,5,3] [] [] t143128 = true := by
  decide +kernel
def t143127 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t143127_ok : checkTreeNode 11 72 11 [4,0,1,6,10,9,2,0,5,3] [] [] t143127 = true := by
  decide +kernel
def t143126 : CertTree := (.conflictDup 1 3 5 7)
theorem t143126_ok : checkTreeNode 11 72 11 [4,10,1,6,0,9,2,0,5,3] [] [] t143126 = true := by
  decide +kernel
def t143125 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143125_ok : checkTreeNode 11 72 11 [4,0,1,6,0,9,2,0,5,3] [10] [] t143125 = true := by
  decide +kernel
def t143124 : CertTree := (.advance 0 3 t177423)
theorem t143124_ok : checkTreeNode 11 72 11 [4,6,1,0,9,0,2,0,5,3] [] [] t143124 = true := by
  dsimp only [t143124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177423_ok]
  decide +kernel
def t143123 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143123_ok : checkTreeNode 11 72 11 [4,0,1,0,8,5,2,10,6,3] [] [] t143123 = true := by
  decide +kernel
def t143122 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143122_ok : checkTreeNode 11 72 11 [4,0,1,10,8,5,2,0,6,3] [] [] t143122 = true := by
  decide +kernel
def t143121 : CertTree := (.conflictDup 0 3 4 7)
theorem t143121_ok : checkTreeNode 11 72 11 [4,10,1,0,8,5,2,0,6,3] [] [] t143121 = true := by
  decide +kernel
def t143120 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143120_ok : checkTreeNode 11 72 11 [4,0,1,0,8,5,2,0,6,3] [10] [] t143120 = true := by
  decide +kernel
def t143119 : CertTree := (.conflictDup 0 3 6 8)
theorem t143119_ok : checkTreeNode 11 72 11 [4,7,1,0,5,0,2,10,6,3] [] [] t143119 = true := by
  decide +kernel
def t143118 : CertTree := (.conflictDup 0 3 5 7)
theorem t143118_ok : checkTreeNode 11 72 11 [4,7,1,0,5,10,2,0,6,3] [] [] t143118 = true := by
  decide +kernel
def t143117 : CertTree := (.conflictDup 0 2 2 4)
theorem t143117_ok : checkTreeNode 11 72 11 [4,7,1,10,5,0,2,0,6,3] [] [] t143117 = true := by
  decide +kernel
def t143116 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143116_ok : checkTreeNode 11 72 11 [4,7,1,0,5,0,2,0,6,3] [10] [] t143116 = true := by
  decide +kernel
def t143115 : CertTree := (.advance 8 10 t177422)
theorem t143115_ok : checkTreeNode 11 72 11 [4,5,1,0,7,0,2,0,8,3] [] [] t143115 = true := by
  dsimp only [t143115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177422_ok]
  decide +kernel
def t103713 : CertTree := (.advance 8 10 t143137)
theorem t103713_ok : checkTreeNode 11 72 10 [5,8,1,0,0,4,2,0,7,3] [] [] t103713 = true := by
  dsimp only [t103713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143137_ok]
  decide +kernel
def t103712 : CertTree := (.branch false t143133 [(3,t143134),(5,t143135),(7,t143136)])
theorem t103712_ok : checkTreeNode 11 72 10 [5,7,1,0,4,0,2,0,6,3] [] [] t103712 = true := by
  dsimp only [t103712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143133_ok,t143134_ok,t143135_ok,t143136_ok]
  decide +kernel
def t103711 : CertTree := (.branch false t143129 [(1,t143130),(3,t143131),(7,t143132)])
theorem t103711_ok : checkTreeNode 11 72 10 [4,0,1,0,6,7,2,0,5,3] [] [] t103711 = true := by
  dsimp only [t103711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143129_ok,t143130_ok,t143131_ok,t143132_ok]
  decide +kernel
def t103710 : CertTree := (.dual 10002 [(833,p 0x99a314818a3122082),(834,p 0x89a314814a3122082)] [])
theorem t103710_ok : checkTreeNode 11 72 10 [4,0,1,6,0,0,2,9,5,3] [] [] t103710 = true := by
  decide +kernel
def t103709 : CertTree := (.branch false t143125 [(1,t143126),(4,t143127),(7,t143128)])
theorem t103709_ok : checkTreeNode 11 72 10 [4,0,1,6,0,9,2,0,5,3] [] [] t103709 = true := by
  dsimp only [t103709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143125_ok,t143126_ok,t143127_ok,t143128_ok]
  decide +kernel
def t103708 : CertTree := (.dual 10003 [(476,p 0x2a520e44731439881cc3162882),(953,p 0x15290722398a18c4122082)] [])
theorem t103708_ok : checkTreeNode 11 72 10 [4,0,1,6,9,0,2,0,5,3] [] [] t103708 = true := by
  decide +kernel
def t103707 : CertTree := (.dual 4 [(1,p 0x890838f2c52902946),(1,p 0x1121071e294a)] [])
theorem t103707_ok : checkTreeNode 11 72 10 [4,9,1,6,0,0,2,0,5,3] [] [] t103707 = true := by
  decide +kernel
def t103706 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103706_ok : checkTreeNode 11 72 10 [4,0,1,6,0,0,2,0,5,3] [9] [] t103706 = true := by
  decide +kernel
def t103705 : CertTree := (.conflictDup 0 3 6 8)
theorem t103705_ok : checkTreeNode 11 72 10 [4,6,1,0,0,0,2,9,5,3] [] [] t103705 = true := by
  decide +kernel
def t103704 : CertTree := (.conflictDup 0 3 5 7)
theorem t103704_ok : checkTreeNode 11 72 10 [4,6,1,0,0,9,2,0,5,3] [] [] t103704 = true := by
  decide +kernel
def t103703 : CertTree := (.advance 0 2 t143124)
theorem t103703_ok : checkTreeNode 11 72 10 [4,6,1,0,9,0,2,0,5,3] [] [] t103703 = true := by
  dsimp only [t103703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143124_ok]
  decide +kernel
def t103702 : CertTree := (.conflictDup 0 2 2 4)
theorem t103702_ok : checkTreeNode 11 72 10 [4,6,1,9,0,0,2,0,5,3] [] [] t103702 = true := by
  decide +kernel
def t103701 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t103701_ok : checkTreeNode 11 72 10 [4,6,1,0,0,0,2,0,5,3] [9] [] t103701 = true := by
  decide +kernel
def t103700 : CertTree := (.branch false t143120 [(1,t143121),(3,t143122),(7,t143123)])
theorem t103700_ok : checkTreeNode 11 72 10 [4,0,1,0,8,5,2,0,6,3] [] [] t103700 = true := by
  dsimp only [t103700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143120_ok,t143121_ok,t143122_ok,t143123_ok]
  decide +kernel
def t103699 : CertTree := (.branch false t143116 [(3,t143117),(5,t143118),(7,t143119)])
theorem t103699_ok : checkTreeNode 11 72 10 [4,7,1,0,5,0,2,0,6,3] [] [] t103699 = true := by
  dsimp only [t103699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143116_ok,t143117_ok,t143118_ok,t143119_ok]
  decide +kernel
def t103698 : CertTree := (.advance 0 3 t143115)
theorem t103698_ok : checkTreeNode 11 72 10 [4,5,1,0,7,0,2,0,8,3] [] [] t103698 = true := by
  dsimp only [t103698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143115_ok]
  decide +kernel
def t64658 : CertTree := (.conflictDup 6 8 8 10)
theorem t64658_ok : checkTreeNode 11 72 9 [5,0,1,0,0,4,2,8,7,3] [] [] t64658 = true := by
  decide +kernel
def t64657 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t64657_ok : checkTreeNode 11 72 9 [5,0,1,0,8,4,2,0,7,3] [] [] t64657 = true := by
  decide +kernel
def t64656 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t64656_ok : checkTreeNode 11 72 9 [5,0,1,8,0,4,2,0,7,3] [] [] t64656 = true := by
  decide +kernel
def t64655 : CertTree := (.advance 1 3 t103713)
theorem t64655_ok : checkTreeNode 11 72 9 [5,8,1,0,0,4,2,0,7,3] [] [] t64655 = true := by
  dsimp only [t64655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103713_ok]
  decide +kernel
def t64654 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64654_ok : checkTreeNode 11 72 9 [5,0,1,0,0,4,2,0,7,3] [8] [] t64654 = true := by
  decide +kernel
def t64653 : CertTree := (.advance 8 10 t103712)
theorem t64653_ok : checkTreeNode 11 72 9 [5,7,1,0,4,0,2,0,6,3] [] [] t64653 = true := by
  dsimp only [t64653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103712_ok]
  decide +kernel
def t64652 : CertTree := (.conflictDup 0 2 8 10)
theorem t64652_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,2,0,8,3] [] [] t64652 = true := by
  decide +kernel
def t64651 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(714,p 0x29291a318a)] [])
theorem t64651_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,2,8,0,3] [] [] t64651 = true := by
  decide +kernel
def t64650 : CertTree := (.conflictDup 0 3 4 6)
theorem t64650_ok : checkTreeNode 11 72 9 [5,6,1,0,4,8,2,0,0,3] [] [] t64650 = true := by
  decide +kernel
def t64649 : CertTree := (.conflictDup 0 3 3 5)
theorem t64649_ok : checkTreeNode 11 72 9 [5,6,1,8,4,0,2,0,0,3] [] [] t64649 = true := by
  decide +kernel
def t64648 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64648_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,2,0,0,3] [8] [] t64648 = true := by
  decide +kernel
def t64647 : CertTree := (.advance 5 7 t103711)
theorem t64647_ok : checkTreeNode 11 72 9 [4,0,1,0,6,7,2,0,5,3] [] [] t64647 = true := by
  dsimp only [t64647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103711_ok]
  decide +kernel
def t64646 : CertTree := (.branch false t103706 [(1,t103707),(4,t103708),(5,t103709),(7,t103710)])
theorem t64646_ok : checkTreeNode 11 72 9 [4,0,1,6,0,0,2,0,5,3] [] [] t64646 = true := by
  dsimp only [t64646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103706_ok,t103707_ok,t103708_ok,t103709_ok,t103710_ok]
  decide +kernel
def t64645 : CertTree := (.branch false t103701 [(3,t103702),(4,t103703),(5,t103704),(7,t103705)])
theorem t64645_ok : checkTreeNode 11 72 9 [4,6,1,0,0,0,2,0,5,3] [] [] t64645 = true := by
  dsimp only [t64645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103701_ok,t103702_ok,t103703_ok,t103704_ok,t103705_ok]
  decide +kernel
def t64644 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64644_ok : checkTreeNode 11 72 9 [4,0,1,0,0,5,2,8,6,3] [] [] t64644 = true := by
  decide +kernel
def t64643 : CertTree := (.advance 8 10 t103700)
theorem t64643_ok : checkTreeNode 11 72 9 [4,0,1,0,8,5,2,0,6,3] [] [] t64643 = true := by
  dsimp only [t64643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103700_ok]
  decide +kernel
def t64642 : CertTree := (.conflictDup 2 4 8 10)
theorem t64642_ok : checkTreeNode 11 72 9 [4,0,1,8,0,5,2,0,6,3] [] [] t64642 = true := by
  decide +kernel
def t64641 : CertTree := (.conflictDup 1 3 8 10)
theorem t64641_ok : checkTreeNode 11 72 9 [4,8,1,0,0,5,2,0,6,3] [] [] t64641 = true := by
  decide +kernel
def t64640 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64640_ok : checkTreeNode 11 72 9 [4,0,1,0,0,5,2,0,6,3] [8] [] t64640 = true := by
  decide +kernel
def t64639 : CertTree := (.advance 8 10 t103699)
theorem t64639_ok : checkTreeNode 11 72 9 [4,7,1,0,5,0,2,0,6,3] [] [] t64639 = true := by
  dsimp only [t64639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103699_ok]
  decide +kernel
def t64638 : CertTree := (.conflictDup 0 3 8 10)
theorem t64638_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,2,0,8,3] [] [] t64638 = true := by
  decide +kernel
def t64637 : CertTree := (.conflictDup 0 2 6 8)
theorem t64637_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,2,8,0,3] [] [] t64637 = true := by
  decide +kernel
def t64636 : CertTree := (.conflictDup 0 2 5 7)
theorem t64636_ok : checkTreeNode 11 72 9 [4,6,1,0,5,8,2,0,0,3] [] [] t64636 = true := by
  decide +kernel
def t64635 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t64635_ok : checkTreeNode 11 72 9 [4,6,1,8,5,0,2,0,0,3] [] [] t64635 = true := by
  decide +kernel
def t64634 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64634_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,2,0,0,3] [8] [] t64634 = true := by
  decide +kernel
def t64633 : CertTree := (.advance 0 2 t103698)
theorem t64633_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,2,0,8,3] [] [] t64633 = true := by
  dsimp only [t64633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103698_ok]
  decide +kernel
def t64632 : CertTree := (.conflictDup 0 3 6 8)
theorem t64632_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,2,8,0,3] [] [] t64632 = true := by
  decide +kernel
def t64631 : CertTree := (.conflictDup 0 3 5 7)
theorem t64631_ok : checkTreeNode 11 72 9 [4,5,1,0,7,8,2,0,0,3] [] [] t64631 = true := by
  decide +kernel
def t64630 : CertTree := (.conflictDup 0 2 2 4)
theorem t64630_ok : checkTreeNode 11 72 9 [4,5,1,8,7,0,2,0,0,3] [] [] t64630 = true := by
  decide +kernel
def t64629 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64629_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,2,0,0,3] [8] [] t64629 = true := by
  decide +kernel
def t33716 : CertTree := (.branch false t64654 [(1,t64655),(3,t64656),(4,t64657),(7,t64658)])
theorem t33716_ok : checkTreeNode 11 72 8 [5,0,1,0,0,4,2,0,7,3] [] [] t33716 = true := by
  dsimp only [t33716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64654_ok,t64655_ok,t64656_ok,t64657_ok,t64658_ok]
  decide +kernel
def t33715 : CertTree := (.dual 9998 [(247,p 0xa94940a49c4a4c44d1483162882),(185,p 0xa94940a49c4a4c44b1483162882),(617,p 0xa94940a49c4a4c44b1483122082),(247,p 0x54a4a0524e44b1483122082),(185,p 0x54a4a0524e3cb1483122082),(62,p 0x4a5214a50e1882)] [])
theorem t33715_ok : checkTreeNode 11 72 8 [5,0,1,0,0,4,2,7,0,3] [] [] t33715 = true := by
  decide +kernel
def t33714 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t33714_ok : checkTreeNode 11 72 8 [5,0,1,0,7,4,2,0,0,3] [] [] t33714 = true := by
  decide +kernel
def t33713 : CertTree := (.dual 10001 [(159,p 0xaaa520e29061e39481ca31e3882),(952,p 0xaaa520e29061e394818a3122082),(1111,p 0x25290a1082)] [])
theorem t33713_ok : checkTreeNode 11 72 8 [5,0,1,7,0,4,2,0,0,3] [] [] t33713 = true := by
  decide +kernel
def t33712 : CertTree := (.dual 10004 [(556,p 0xaaa520e29062278e41852082102),(555,p 0x551210710830f24420c2104),(556,p 0x2a89083884187922106),(555,p 0x1544841c5922106),(2222,p 0x4a52)] [])
theorem t33712_ok : checkTreeNode 11 72 8 [5,7,1,0,0,4,2,0,0,3] [] [] t33712 = true := by
  decide +kernel
def t33711 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t33711_ok : checkTreeNode 11 72 8 [5,0,1,0,0,4,2,0,0,3] [7] [] t33711 = true := by
  decide +kernel
def t33710 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33710_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,2,7,5,3] [] [] t33710 = true := by
  decide +kernel
def t33709 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t33709_ok : checkTreeNode 11 72 8 [6,0,1,0,4,7,2,0,5,3] [] [] t33709 = true := by
  decide +kernel
def t33708 : CertTree := (.conflictDup 2 4 8 10)
theorem t33708_ok : checkTreeNode 11 72 8 [6,0,1,7,4,0,2,0,5,3] [] [] t33708 = true := by
  decide +kernel
def t33707 : CertTree := (.conflictDup 1 3 8 10)
theorem t33707_ok : checkTreeNode 11 72 8 [6,7,1,0,4,0,2,0,5,3] [] [] t33707 = true := by
  decide +kernel
def t33706 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33706_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,2,0,5,3] [7] [] t33706 = true := by
  decide +kernel
def t33705 : CertTree := (.conflictDup 6 8 8 10)
theorem t33705_ok : checkTreeNode 11 72 8 [5,0,1,0,4,0,2,7,6,3] [] [] t33705 = true := by
  decide +kernel
def t33704 : CertTree := (.conflictDup 5 7 8 10)
theorem t33704_ok : checkTreeNode 11 72 8 [5,0,1,0,4,7,2,0,6,3] [] [] t33704 = true := by
  decide +kernel
def t33703 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33703_ok : checkTreeNode 11 72 8 [5,0,1,7,4,0,2,0,6,3] [] [] t33703 = true := by
  decide +kernel
def t33702 : CertTree := (.advance 1 3 t64653)
theorem t33702_ok : checkTreeNode 11 72 8 [5,7,1,0,4,0,2,0,6,3] [] [] t33702 = true := by
  dsimp only [t33702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64653_ok]
  decide +kernel
def t33701 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33701_ok : checkTreeNode 11 72 8 [5,0,1,0,4,0,2,0,6,3] [7] [] t33701 = true := by
  decide +kernel
def t33700 : CertTree := (.branch false t64648 [(3,t64649),(5,t64650),(7,t64651),(8,t64652)])
theorem t33700_ok : checkTreeNode 11 72 8 [5,6,1,0,4,0,2,0,0,3] [] [] t33700 = true := by
  dsimp only [t33700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64648_ok,t64649_ok,t64650_ok,t64651_ok,t64652_ok]
  decide +kernel
def t33699 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33699_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,2,7,5,3] [] [] t33699 = true := by
  decide +kernel
def t33698 : CertTree := (.advance 8 10 t64647)
theorem t33698_ok : checkTreeNode 11 72 8 [4,0,1,0,6,7,2,0,5,3] [] [] t33698 = true := by
  dsimp only [t33698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64647_ok]
  decide +kernel
def t33697 : CertTree := (.conflictDup 2 4 8 10)
theorem t33697_ok : checkTreeNode 11 72 8 [4,0,1,7,6,0,2,0,5,3] [] [] t33697 = true := by
  decide +kernel
def t33696 : CertTree := (.conflictDup 1 3 8 10)
theorem t33696_ok : checkTreeNode 11 72 8 [4,7,1,0,6,0,2,0,5,3] [] [] t33696 = true := by
  decide +kernel
def t33695 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33695_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,2,0,5,3] [7] [] t33695 = true := by
  decide +kernel
def t33694 : CertTree := (.advance 8 10 t64646)
theorem t33694_ok : checkTreeNode 11 72 8 [4,0,1,6,0,0,2,0,5,3] [] [] t33694 = true := by
  dsimp only [t33694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64646_ok]
  decide +kernel
def t33693 : CertTree := (.advance 8 10 t64645)
theorem t33693_ok : checkTreeNode 11 72 8 [4,6,1,0,0,0,2,0,5,3] [] [] t33693 = true := by
  dsimp only [t33693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64645_ok]
  decide +kernel
def t33692 : CertTree := (.branch false t64640 [(1,t64641),(3,t64642),(4,t64643),(7,t64644)])
theorem t33692_ok : checkTreeNode 11 72 8 [4,0,1,0,0,5,2,0,6,3] [] [] t33692 = true := by
  dsimp only [t33692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64640_ok,t64641_ok,t64642_ok,t64643_ok,t64644_ok]
  decide +kernel
def t33691 : CertTree := (.conflictDup 6 8 8 10)
theorem t33691_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,2,7,6,3] [] [] t33691 = true := by
  decide +kernel
def t33690 : CertTree := (.conflictDup 5 7 8 10)
theorem t33690_ok : checkTreeNode 11 72 8 [4,0,1,0,5,7,2,0,6,3] [] [] t33690 = true := by
  decide +kernel
def t33689 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33689_ok : checkTreeNode 11 72 8 [4,0,1,7,5,0,2,0,6,3] [] [] t33689 = true := by
  decide +kernel
def t33688 : CertTree := (.advance 1 3 t64639)
theorem t33688_ok : checkTreeNode 11 72 8 [4,7,1,0,5,0,2,0,6,3] [] [] t33688 = true := by
  dsimp only [t33688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64639_ok]
  decide +kernel
def t33687 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33687_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,2,0,6,3] [7] [] t33687 = true := by
  decide +kernel
def t33686 : CertTree := (.branch false t64634 [(3,t64635),(5,t64636),(7,t64637),(8,t64638)])
theorem t33686_ok : checkTreeNode 11 72 8 [4,6,1,0,5,0,2,0,0,3] [] [] t33686 = true := by
  dsimp only [t33686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64634_ok,t64635_ok,t64636_ok,t64637_ok,t64638_ok]
  decide +kernel
def t33685 : CertTree := (.conflictDup 0 3 8 10)
theorem t33685_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,2,0,7,3] [] [] t33685 = true := by
  decide +kernel
def t33684 : CertTree := (.conflictDup 0 2 6 8)
theorem t33684_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,2,7,0,3] [] [] t33684 = true := by
  decide +kernel
def t33683 : CertTree := (.conflictDup 0 2 5 7)
theorem t33683_ok : checkTreeNode 11 72 8 [4,5,1,0,0,7,2,0,0,3] [] [] t33683 = true := by
  decide +kernel
def t33682 : CertTree := (.branch false t64629 [(3,t64630),(5,t64631),(7,t64632),(8,t64633)])
theorem t33682_ok : checkTreeNode 11 72 8 [4,5,1,0,7,0,2,0,0,3] [] [] t33682 = true := by
  dsimp only [t33682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64629_ok,t64630_ok,t64631_ok,t64632_ok,t64633_ok]
  decide +kernel
def t33681 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t33681_ok : checkTreeNode 11 72 8 [4,5,1,7,0,0,2,0,0,3] [] [] t33681 = true := by
  decide +kernel
def t33680 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t33680_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,2,0,0,3] [7] [] t33680 = true := by
  decide +kernel
def t14807 : CertTree := (.branch false t33711 [(1,t33712),(3,t33713),(4,t33714),(7,t33715),(8,t33716)])
theorem t14807_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,2,0,0,3] [] [] t14807 = true := by
  dsimp only [t14807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33711_ok,t33712_ok,t33713_ok,t33714_ok,t33715_ok,t33716_ok]
  decide +kernel
def t14806 : CertTree := (.conflictDup 6 8 8 10)
theorem t14806_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,2,6,5,3] [] [] t14806 = true := by
  decide +kernel
def t14805 : CertTree := (.conflictDup 5 7 8 10)
theorem t14805_ok : checkTreeNode 11 72 7 [0,0,1,0,4,6,2,0,5,3] [] [] t14805 = true := by
  decide +kernel
def t14804 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731031862cb),(2,p 0x2a520e4473143188249),(2,p 0x29081e318a1c7),(1,p 0x318c145),(9,p 0x3)] [])
theorem t14804_ok : checkTreeNode 11 72 7 [0,0,1,6,4,0,2,0,5,3] [] [] t14804 = true := by
  decide +kernel
def t14803 : CertTree := (.dual 10000 [(909,p 0x54a41ca90628f18830a410b),(909,p 0x108403),(4546,p 0x3)] [])
theorem t14803_ok : checkTreeNode 11 72 7 [0,6,1,0,4,0,2,0,5,3] [] [] t14803 = true := by
  decide +kernel
def t14802 : CertTree := (.branch false t33706 [(1,t33707),(3,t33708),(5,t33709),(7,t33710)])
theorem t14802_ok : checkTreeNode 11 72 7 [6,0,1,0,4,0,2,0,5,3] [] [] t14802 = true := by
  dsimp only [t14802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33706_ok,t33707_ok,t33708_ok,t33709_ok,t33710_ok]
  decide +kernel
def t14801 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14801_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,2,0,5,3] [6] [] t14801 = true := by
  decide +kernel
def t14800 : CertTree := (.branch false t33701 [(1,t33702),(3,t33703),(5,t33704),(7,t33705)])
theorem t14800_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,2,0,6,3] [] [] t14800 = true := by
  dsimp only [t14800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33701_ok,t33702_ok,t33703_ok,t33704_ok,t33705_ok]
  decide +kernel
def t14799 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14799_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,2,6,0,3] [] [] t14799 = true := by
  decide +kernel
def t14798 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14798_ok : checkTreeNode 11 72 7 [5,0,1,0,4,6,2,0,0,3] [] [] t14798 = true := by
  decide +kernel
def t14797 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14797_ok : checkTreeNode 11 72 7 [5,0,1,6,4,0,2,0,0,3] [] [] t14797 = true := by
  decide +kernel
def t14796 : CertTree := (.advance 1 3 t33700)
theorem t14796_ok : checkTreeNode 11 72 7 [5,6,1,0,4,0,2,0,0,3] [] [] t14796 = true := by
  dsimp only [t14796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33700_ok]
  decide +kernel
def t14795 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14795_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,2,0,0,3] [6] [] t14795 = true := by
  decide +kernel
def t14794 : CertTree := (.conflictDup 6 8 8 10)
theorem t14794_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,2,6,5,3] [] [] t14794 = true := by
  decide +kernel
def t14793 : CertTree := (.conflictDup 5 7 8 10)
theorem t14793_ok : checkTreeNode 11 72 7 [4,0,1,0,0,6,2,0,5,3] [] [] t14793 = true := by
  decide +kernel
def t14792 : CertTree := (.branch false t33695 [(1,t33696),(3,t33697),(5,t33698),(7,t33699)])
theorem t14792_ok : checkTreeNode 11 72 7 [4,0,1,0,6,0,2,0,5,3] [] [] t14792 = true := by
  dsimp only [t14792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33695_ok,t33696_ok,t33697_ok,t33698_ok,t33699_ok]
  decide +kernel
def t14791 : CertTree := (.advance 2 4 t33694)
theorem t14791_ok : checkTreeNode 11 72 7 [4,0,1,6,0,0,2,0,5,3] [] [] t14791 = true := by
  dsimp only [t14791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33694_ok]
  decide +kernel
def t14790 : CertTree := (.advance 1 3 t33693)
theorem t14790_ok : checkTreeNode 11 72 7 [4,6,1,0,0,0,2,0,5,3] [] [] t14790 = true := by
  dsimp only [t14790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33693_ok]
  decide +kernel
def t14789 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14789_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,2,0,5,3] [6] [] t14789 = true := by
  decide +kernel
def t14788 : CertTree := (.advance 5 7 t33692)
theorem t14788_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,2,0,6,3] [] [] t14788 = true := by
  dsimp only [t14788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33692_ok]
  decide +kernel
def t14787 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14787_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,2,6,0,3] [] [] t14787 = true := by
  decide +kernel
def t14786 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14786_ok : checkTreeNode 11 72 7 [4,0,1,0,6,5,2,0,0,3] [] [] t14786 = true := by
  decide +kernel
def t14785 : CertTree := (.conflictDup 2 4 5 7)
theorem t14785_ok : checkTreeNode 11 72 7 [4,0,1,6,0,5,2,0,0,3] [] [] t14785 = true := by
  decide +kernel
def t14784 : CertTree := (.conflictDup 1 3 5 7)
theorem t14784_ok : checkTreeNode 11 72 7 [4,6,1,0,0,5,2,0,0,3] [] [] t14784 = true := by
  decide +kernel
def t14783 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t14783_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,2,0,0,3] [6] [] t14783 = true := by
  decide +kernel
def t14782 : CertTree := (.branch false t33687 [(1,t33688),(3,t33689),(5,t33690),(7,t33691)])
theorem t14782_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,2,0,6,3] [] [] t14782 = true := by
  dsimp only [t14782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33687_ok,t33688_ok,t33689_ok,t33690_ok,t33691_ok]
  decide +kernel
def t14781 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14781_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,2,6,0,3] [] [] t14781 = true := by
  decide +kernel
def t14780 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14780_ok : checkTreeNode 11 72 7 [4,0,1,0,5,6,2,0,0,3] [] [] t14780 = true := by
  decide +kernel
def t14779 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14779_ok : checkTreeNode 11 72 7 [4,0,1,6,5,0,2,0,0,3] [] [] t14779 = true := by
  decide +kernel
def t14778 : CertTree := (.advance 1 3 t33686)
theorem t14778_ok : checkTreeNode 11 72 7 [4,6,1,0,5,0,2,0,0,3] [] [] t14778 = true := by
  dsimp only [t14778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33686_ok]
  decide +kernel
def t14777 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14777_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,2,0,0,3] [6] [] t14777 = true := by
  decide +kernel
def t14776 : CertTree := (.branch false t33680 [(3,t33681),(4,t33682),(5,t33683),(7,t33684),(8,t33685)])
theorem t14776_ok : checkTreeNode 11 72 7 [4,5,1,0,0,0,2,0,0,3] [] [] t14776 = true := by
  dsimp only [t14776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33680_ok,t33681_ok,t33682_ok,t33683_ok,t33684_ok,t33685_ok]
  decide +kernel
def t4970 : CertTree := (.dual 10005 [(556,p 0xa94838a41889e3906349),(1111,p 0x99083884187922106247),(4444,p 0x3)] [])
theorem t4970_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,2,0,5,3] [] [] t4970 = true := by
  decide +kernel
def t4969 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e31062cb),(2,p 0xa94940a49c79a2906249),(2,p 0x1529281a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t4969_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,2,5,0,3] [] [] t4969 = true := by
  decide +kernel
def t4968 : CertTree := (.dual 10006 [(313,p 0x1554a41c520c29051e39062cb),(312,p 0x1554a41c520c21051e31062cb),(313,p 0x1554a41c520c21051e31062c7),(937,p 0x5252143),(5000,p 0x3)] [])
theorem t4968_ok : checkTreeNode 11 72 6 [0,0,1,0,5,4,2,0,0,3] [] [] t4968 = true := by
  decide +kernel
def t4967 : CertTree := (.conflictDup 2 4 5 7)
theorem t4967_ok : checkTreeNode 11 72 6 [0,0,1,5,0,4,2,0,0,3] [] [] t4967 = true := by
  decide +kernel
def t4966 : CertTree := (.conflictDup 1 3 5 7)
theorem t4966_ok : checkTreeNode 11 72 6 [0,5,1,0,0,4,2,0,0,3] [] [] t4966 = true := by
  decide +kernel
def t4965 : CertTree := (.advance 5 7 t14807)
theorem t4965_ok : checkTreeNode 11 72 6 [5,0,1,0,0,4,2,0,0,3] [] [] t4965 = true := by
  dsimp only [t4965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14807_ok]
  decide +kernel
def t4964 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e31062cb),(2,p 0x2aa94838841879a2906249),(2,p 0x1529081a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t4964_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,2,0,0,3] [5] [] t4964 = true := by
  decide +kernel
def t4963 : CertTree := (.branch false t14801 [(0,t14802),(1,t14803),(3,t14804),(5,t14805),(7,t14806)])
theorem t4963_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,2,0,5,3] [] [] t4963 = true := by
  dsimp only [t4963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14801_ok,t14802_ok,t14803_ok,t14804_ok,t14805_ok,t14806_ok]
  decide +kernel
def t4962 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a29062c7),(295,p 0x15292814939120c51629061c7),(294,p 0x54a4a02908145),(1176,p 0x143)] [])
theorem t4962_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,2,5,0,3] [] [] t4962 = true := by
  decide +kernel
def t4961 : CertTree := (.dual 10006 [(313,p 0x1554a41c520c29051e39062cb),(312,p 0x1554a41c520c21051e31062cb),(313,p 0x1554a41c520c21051e31062c7),(937,p 0x5252143),(5000,p 0x3)] [])
theorem t4961_ok : checkTreeNode 11 72 6 [0,0,1,0,4,5,2,0,0,3] [] [] t4961 = true := by
  decide +kernel
def t4960 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731031862cb),(2,p 0xaaa520e4473143188249),(2,p 0x1529081e318a1c7),(1,p 0xa4a4318c145),(9,p 0x3)] [])
theorem t4960_ok : checkTreeNode 11 72 6 [0,0,1,5,4,0,2,0,0,3] [] [] t4960 = true := by
  decide +kernel
def t4959 : CertTree := (.dual 10002 [(345,p 0x1554a41ca94628f1c830e410b),(517,p 0x1554a41c890628b14830a4107),(345,p 0x1554941c78e628b14830a4107),(1724,p 0x129483),(3966,p 0x3)] [])
theorem t4959_ok : checkTreeNode 11 72 6 [0,5,1,0,4,0,2,0,0,3] [] [] t4959 = true := by
  decide +kernel
def t4958 : CertTree := (.branch false t14795 [(1,t14796),(3,t14797),(5,t14798),(7,t14799),(8,t14800)])
theorem t4958_ok : checkTreeNode 11 72 6 [5,0,1,0,4,0,2,0,0,3] [] [] t4958 = true := by
  dsimp only [t4958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14795_ok,t14796_ok,t14797_ok,t14798_ok,t14799_ok,t14800_ok]
  decide +kernel
def t4957 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t4957_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,2,0,0,3] [5] [] t4957 = true := by
  decide +kernel
def t4956 : CertTree := (.branch false t14789 [(1,t14790),(3,t14791),(4,t14792),(5,t14793),(7,t14794)])
theorem t4956_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,2,0,5,3] [] [] t4956 = true := by
  dsimp only [t4956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14789_ok,t14790_ok,t14791_ok,t14792_ok,t14793_ok,t14794_ok]
  decide +kernel
def t4955 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t4955_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,2,5,0,3] [] [] t4955 = true := by
  decide +kernel
def t4954 : CertTree := (.branch false t14783 [(1,t14784),(3,t14785),(4,t14786),(7,t14787),(8,t14788)])
theorem t4954_ok : checkTreeNode 11 72 6 [4,0,1,0,0,5,2,0,0,3] [] [] t4954 = true := by
  dsimp only [t4954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14783_ok,t14784_ok,t14785_ok,t14786_ok,t14787_ok,t14788_ok]
  decide +kernel
def t4953 : CertTree := (.branch false t14777 [(1,t14778),(3,t14779),(5,t14780),(7,t14781),(8,t14782)])
theorem t4953_ok : checkTreeNode 11 72 6 [4,0,1,0,5,0,2,0,0,3] [] [] t4953 = true := by
  dsimp only [t4953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14777_ok,t14778_ok,t14779_ok,t14780_ok,t14781_ok,t14782_ok]
  decide +kernel
def t4952 : CertTree := (.dual 10000 [(154,p 0x1554a41ca9e39481ca3162882),(308,p 0x1554a41c99e39481ca3162882),(153,p 0x1554a41c99e39481ca3162082),(616,p 0x1554a41c89e294814a3122082),(307,p 0x2a890838f14a5121882),(1231,p 0x4a52)] [])
theorem t4952_ok : checkTreeNode 11 72 6 [4,0,1,5,0,0,2,0,0,3] [] [] t4952 = true := by
  decide +kernel
def t4951 : CertTree := (.advance 1 3 t14776)
theorem t4951_ok : checkTreeNode 11 72 6 [4,5,1,0,0,0,2,0,0,3] [] [] t4951 = true := by
  dsimp only [t4951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14776_ok]
  decide +kernel
def t4950 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t4950_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,2,0,0,3] [5] [] t4950 = true := by
  decide +kernel
def t1286 : CertTree := (.dual 10002 [(333,p 0x2a525029272289a2906249),(1000,p 0x2a525029272279a2906249),(334,p 0x2a525029272279221061c7),(333,p 0x294a1c3)] [])
theorem t1286_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,2,4,0,3] [] [] t1286 = true := by
  decide +kernel
def t1285 : CertTree := (.branch false t4964 [(0,t4965),(1,t4966),(3,t4967),(4,t4968),(7,t4969),(8,t4970)])
theorem t1285_ok : checkTreeNode 11 72 5 [0,0,1,0,0,4,2,0,0,3] [] [] t1285 = true := by
  dsimp only [t1285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4964_ok,t4965_ok,t4966_ok,t4967_ok,t4968_ok,t4969_ok,t4970_ok]
  decide +kernel
def t1284 : CertTree := (.branch false t4957 [(0,t4958),(1,t4959),(3,t4960),(5,t4961),(7,t4962),(8,t4963)])
theorem t1284_ok : checkTreeNode 11 72 5 [0,0,1,0,4,0,2,0,0,3] [] [] t1284 = true := by
  dsimp only [t1284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4957_ok,t4958_ok,t4959_ok,t4960_ok,t4961_ok,t4962_ok,t4963_ok]
  decide +kernel
def t1283 : CertTree := (.dual 9999 [(833,p 0x2aa9483933c629031462c9),(417,p 0x2aa9283913462903146249),(208,p 0x2aa90838f3452902946249),(209,p 0xa4a4318c1c3),(416,p 0x149483),(3542,p 0x3)] [])
theorem t1283_ok : checkTreeNode 11 72 5 [0,0,1,4,0,0,2,0,0,3] [] [] t1283 = true := by
  decide +kernel
def t1282 : CertTree := (.dual 10000 [(1111,p 0x2aa9483913cb14830a4109),(1111,p 0x1544841c79a4884187),(556,p 0xa4a478a5287),(555,p 0xa5283)] [])
theorem t1282_ok : checkTreeNode 11 72 5 [0,4,1,0,0,0,2,0,0,3] [] [] t1282 = true := by
  decide +kernel
def t1281 : CertTree := (.branch false t4950 [(1,t4951),(3,t4952),(4,t4953),(5,t4954),(7,t4955),(8,t4956)])
theorem t1281_ok : checkTreeNode 11 72 5 [4,0,1,0,0,0,2,0,0,3] [] [] t1281 = true := by
  dsimp only [t1281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4950_ok,t4951_ok,t4952_ok,t4953_ok,t4954_ok,t4955_ok,t4956_ok]
  decide +kernel
end Pure11L72
