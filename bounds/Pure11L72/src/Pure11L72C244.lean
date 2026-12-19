import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t177174 : CertTree := (.conflictDup 4 6 7 10)
theorem t177174_ok : checkTreeNode 11 72 12 [2,0,1,4,11,8,7,10,6,3] [] [] t177174 = true := by
  decide +kernel
def t177173 : CertTree := (.conflictDup 1 4 7 9)
theorem t177173_ok : checkTreeNode 11 72 12 [2,11,1,4,0,8,7,10,6,3] [] [] t177173 = true := by
  decide +kernel
def t177172 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177172_ok : checkTreeNode 11 72 12 [2,0,1,4,0,8,7,10,6,3] [11] [] t177172 = true := by
  decide +kernel
def t177171 : CertTree := (.conflictDup 2 5 7 9)
theorem t177171_ok : checkTreeNode 11 72 12 [2,0,1,4,11,7,8,10,6,3] [] [] t177171 = true := by
  decide +kernel
def t177170 : CertTree := (.conflictDup 1 4 7 9)
theorem t177170_ok : checkTreeNode 11 72 12 [2,11,1,4,0,7,8,10,6,3] [] [] t177170 = true := by
  decide +kernel
def t177169 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177169_ok : checkTreeNode 11 72 12 [2,0,1,4,0,7,8,10,6,3] [11] [] t177169 = true := by
  decide +kernel
def t177168 : CertTree := (.conflictDup 2 5 7 9)
theorem t177168_ok : checkTreeNode 11 72 12 [2,0,1,4,11,6,8,9,7,3] [] [] t177168 = true := by
  decide +kernel
def t177167 : CertTree := (.conflictDup 1 4 7 9)
theorem t177167_ok : checkTreeNode 11 72 12 [2,11,1,4,0,6,8,9,7,3] [] [] t177167 = true := by
  decide +kernel
def t177166 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177166_ok : checkTreeNode 11 72 12 [2,0,1,4,0,6,8,9,7,3] [11] [] t177166 = true := by
  decide +kernel
def t142768 : CertTree := (.branch false t177172 [(1,t177173),(4,t177174)])
theorem t142768_ok : checkTreeNode 11 72 11 [2,0,1,4,0,8,7,10,6,3] [] [] t142768 = true := by
  dsimp only [t142768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177172_ok,t177173_ok,t177174_ok]
  decide +kernel
def t142767 : CertTree := (.conflictDup 2 5 5 7)
theorem t142767_ok : checkTreeNode 11 72 11 [2,0,1,4,10,8,7,0,6,3] [] [] t142767 = true := by
  decide +kernel
def t142766 : CertTree := (.conflictDup 1 4 5 7)
theorem t142766_ok : checkTreeNode 11 72 11 [2,10,1,4,0,8,7,0,6,3] [] [] t142766 = true := by
  decide +kernel
def t142765 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142765_ok : checkTreeNode 11 72 11 [2,0,1,4,0,8,7,0,6,3] [10] [] t142765 = true := by
  decide +kernel
def t142764 : CertTree := (.branch false t177169 [(1,t177170),(4,t177171)])
theorem t142764_ok : checkTreeNode 11 72 11 [2,0,1,4,0,7,8,10,6,3] [] [] t142764 = true := by
  dsimp only [t142764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177169_ok,t177170_ok,t177171_ok]
  decide +kernel
def t142763 : CertTree := (.conflictDup 2 5 5 7)
theorem t142763_ok : checkTreeNode 11 72 11 [2,0,1,4,10,7,8,0,6,3] [] [] t142763 = true := by
  decide +kernel
def t142762 : CertTree := (.conflictDup 1 4 5 7)
theorem t142762_ok : checkTreeNode 11 72 11 [2,10,1,4,0,7,8,0,6,3] [] [] t142762 = true := by
  decide +kernel
def t142761 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142761_ok : checkTreeNode 11 72 11 [2,0,1,4,0,7,8,0,6,3] [10] [] t142761 = true := by
  decide +kernel
def t142760 : CertTree := (.branch false t177166 [(1,t177167),(4,t177168)])
theorem t142760_ok : checkTreeNode 11 72 11 [2,0,1,4,0,6,8,9,7,3] [] [] t142760 = true := by
  dsimp only [t142760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177166_ok,t177167_ok,t177168_ok]
  decide +kernel
def t142759 : CertTree := (.conflictDup 3 6 7 10)
theorem t142759_ok : checkTreeNode 11 72 11 [2,0,1,4,10,6,7,9,8,3] [] [] t142759 = true := by
  decide +kernel
def t142758 : CertTree := (.conflictDup 1 3 8 10)
theorem t142758_ok : checkTreeNode 11 72 11 [2,10,1,4,0,6,7,9,8,3] [] [] t142758 = true := by
  decide +kernel
def t142757 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142757_ok : checkTreeNode 11 72 11 [2,0,1,4,0,6,7,9,8,3] [10] [] t142757 = true := by
  decide +kernel
def t103328 : CertTree := (.branch false t142765 [(1,t142766),(4,t142767),(7,t142768)])
theorem t103328_ok : checkTreeNode 11 72 10 [2,0,1,4,0,8,7,0,6,3] [] [] t103328 = true := by
  dsimp only [t103328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142765_ok,t142766_ok,t142767_ok,t142768_ok]
  decide +kernel
def t103327 : CertTree := (.branch false t142761 [(1,t142762),(4,t142763),(7,t142764)])
theorem t103327_ok : checkTreeNode 11 72 10 [2,0,1,4,0,7,8,0,6,3] [] [] t103327 = true := by
  dsimp only [t103327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142761_ok,t142762_ok,t142763_ok,t142764_ok]
  decide +kernel
def t103326 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t103326_ok : checkTreeNode 11 72 10 [2,0,1,4,0,8,6,9,7,3] [] [] t103326 = true := by
  decide +kernel
def t103325 : CertTree := (.conflictDup 2 5 5 7)
theorem t103325_ok : checkTreeNode 11 72 10 [2,0,1,4,9,8,6,0,7,3] [] [] t103325 = true := by
  decide +kernel
def t103324 : CertTree := (.conflictDup 1 3 8 10)
theorem t103324_ok : checkTreeNode 11 72 10 [2,9,1,4,0,8,6,0,7,3] [] [] t103324 = true := by
  decide +kernel
def t103323 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103323_ok : checkTreeNode 11 72 10 [2,0,1,4,0,8,6,0,7,3] [9] [] t103323 = true := by
  decide +kernel
def t103322 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t103322_ok : checkTreeNode 11 72 10 [2,0,1,4,0,7,6,9,8,3] [] [] t103322 = true := by
  decide +kernel
def t103321 : CertTree := (.conflictDup 3 5 5 7)
theorem t103321_ok : checkTreeNode 11 72 10 [2,0,1,4,9,7,6,0,8,3] [] [] t103321 = true := by
  decide +kernel
def t103320 : CertTree := (.conflictDup 0 2 8 10)
theorem t103320_ok : checkTreeNode 11 72 10 [2,9,1,4,0,7,6,0,8,3] [] [] t103320 = true := by
  decide +kernel
def t103319 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103319_ok : checkTreeNode 11 72 10 [2,0,1,4,0,7,6,0,8,3] [9] [] t103319 = true := by
  decide +kernel
def t103318 : CertTree := (.advance 8 10 t142760)
theorem t103318_ok : checkTreeNode 11 72 10 [2,0,1,4,0,6,8,9,7,3] [] [] t103318 = true := by
  dsimp only [t103318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142760_ok]
  decide +kernel
def t103317 : CertTree := (.conflictDup 2 5 5 7)
theorem t103317_ok : checkTreeNode 11 72 10 [2,0,1,4,9,6,8,0,7,3] [] [] t103317 = true := by
  decide +kernel
def t103316 : CertTree := (.conflictDup 1 3 8 10)
theorem t103316_ok : checkTreeNode 11 72 10 [2,9,1,4,0,6,8,0,7,3] [] [] t103316 = true := by
  decide +kernel
def t103315 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103315_ok : checkTreeNode 11 72 10 [2,0,1,4,0,6,8,0,7,3] [9] [] t103315 = true := by
  decide +kernel
def t103314 : CertTree := (.branch false t142757 [(1,t142758),(4,t142759)])
theorem t103314_ok : checkTreeNode 11 72 10 [2,0,1,4,0,6,7,9,8,3] [] [] t103314 = true := by
  dsimp only [t103314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142757_ok,t142758_ok,t142759_ok]
  decide +kernel
def t103313 : CertTree := (.conflictDup 3 5 5 7)
theorem t103313_ok : checkTreeNode 11 72 10 [2,0,1,4,9,6,7,0,8,3] [] [] t103313 = true := by
  decide +kernel
def t103312 : CertTree := (.conflictDup 0 2 8 10)
theorem t103312_ok : checkTreeNode 11 72 10 [2,9,1,4,0,6,7,0,8,3] [] [] t103312 = true := by
  decide +kernel
def t103311 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103311_ok : checkTreeNode 11 72 10 [2,0,1,4,0,6,7,0,8,3] [9] [] t103311 = true := by
  decide +kernel
def t64135 : CertTree := (.dual 10002 [(1111,p 0x89e314818a3122082),(556,p 0x89a294814a3122082)] [])
theorem t64135_ok : checkTreeNode 11 72 9 [2,0,1,4,0,0,7,8,6,3] [] [] t64135 = true := by
  decide +kernel
def t64134 : CertTree := (.advance 8 10 t103328)
theorem t64134_ok : checkTreeNode 11 72 9 [2,0,1,4,0,8,7,0,6,3] [] [] t64134 = true := by
  dsimp only [t64134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103328_ok]
  decide +kernel
def t64133 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64133_ok : checkTreeNode 11 72 9 [2,0,1,4,8,0,7,0,6,3] [] [] t64133 = true := by
  decide +kernel
def t64132 : CertTree := (.conflictDup 1 3 8 10)
theorem t64132_ok : checkTreeNode 11 72 9 [2,8,1,4,0,0,7,0,6,3] [] [] t64132 = true := by
  decide +kernel
def t64131 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64131_ok : checkTreeNode 11 72 9 [2,0,1,4,0,0,7,0,6,3] [8] [] t64131 = true := by
  decide +kernel
def t64130 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t64130_ok : checkTreeNode 11 72 9 [2,0,1,4,0,7,0,8,6,3] [] [] t64130 = true := by
  decide +kernel
def t64129 : CertTree := (.advance 8 10 t103327)
theorem t64129_ok : checkTreeNode 11 72 9 [2,0,1,4,0,7,8,0,6,3] [] [] t64129 = true := by
  dsimp only [t64129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103327_ok]
  decide +kernel
def t64128 : CertTree := (.dual 10000 [(385,p 0x2aa92730739439c81ce3162882),(1153,p 0x55320e6122082),(385,p 0x39ce)] [])
theorem t64128_ok : checkTreeNode 11 72 9 [2,0,1,4,8,7,0,0,6,3] [] [] t64128 = true := by
  decide +kernel
def t64127 : CertTree := (.conflictDup 1 3 8 10)
theorem t64127_ok : checkTreeNode 11 72 9 [2,8,1,4,0,7,0,0,6,3] [] [] t64127 = true := by
  decide +kernel
def t64126 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t64126_ok : checkTreeNode 11 72 9 [2,0,1,4,0,7,0,0,6,3] [8] [] t64126 = true := by
  decide +kernel
def t64125 : CertTree := (.dual 10002 [(1111,p 0x89e314818a3122082),(556,p 0x89a294814a3122082)] [])
theorem t64125_ok : checkTreeNode 11 72 9 [2,0,1,4,0,0,6,8,7,3] [] [] t64125 = true := by
  decide +kernel
def t64124 : CertTree := (.branch false t103323 [(1,t103324),(4,t103325),(7,t103326)])
theorem t64124_ok : checkTreeNode 11 72 9 [2,0,1,4,0,8,6,0,7,3] [] [] t64124 = true := by
  dsimp only [t64124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103323_ok,t103324_ok,t103325_ok,t103326_ok]
  decide +kernel
def t64123 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64123_ok : checkTreeNode 11 72 9 [2,0,1,4,8,0,6,0,7,3] [] [] t64123 = true := by
  decide +kernel
def t64122 : CertTree := (.conflictDup 0 2 8 10)
theorem t64122_ok : checkTreeNode 11 72 9 [2,8,1,4,0,0,6,0,7,3] [] [] t64122 = true := by
  decide +kernel
def t64121 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64121_ok : checkTreeNode 11 72 9 [2,0,1,4,0,0,6,0,7,3] [8] [] t64121 = true := by
  decide +kernel
def t64120 : CertTree := (.branch false t103319 [(1,t103320),(4,t103321),(7,t103322)])
theorem t64120_ok : checkTreeNode 11 72 9 [2,0,1,4,0,7,6,0,8,3] [] [] t64120 = true := by
  dsimp only [t64120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103319_ok,t103320_ok,t103321_ok,t103322_ok]
  decide +kernel
def t64119 : CertTree := (.dual 10002 [(1111,p 0x2a525029271e314818a3122082),(556,p 0x2a525029271a294814a3122082)] [])
theorem t64119_ok : checkTreeNode 11 72 9 [2,0,1,4,0,7,6,8,0,3] [] [] t64119 = true := by
  decide +kernel
def t64118 : CertTree := (.conflictDup 2 5 5 7)
theorem t64118_ok : checkTreeNode 11 72 9 [2,0,1,4,8,7,6,0,0,3] [] [] t64118 = true := by
  decide +kernel
def t64117 : CertTree := (.conflictDup 1 4 5 7)
theorem t64117_ok : checkTreeNode 11 72 9 [2,8,1,4,0,7,6,0,0,3] [] [] t64117 = true := by
  decide +kernel
def t64116 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t64116_ok : checkTreeNode 11 72 9 [2,0,1,4,0,7,6,0,0,3] [8] [] t64116 = true := by
  decide +kernel
def t64115 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t64115_ok : checkTreeNode 11 72 9 [2,0,1,4,0,6,0,8,7,3] [] [] t64115 = true := by
  decide +kernel
def t64114 : CertTree := (.branch false t103315 [(1,t103316),(4,t103317),(7,t103318)])
theorem t64114_ok : checkTreeNode 11 72 9 [2,0,1,4,0,6,8,0,7,3] [] [] t64114 = true := by
  dsimp only [t64114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103315_ok,t103316_ok,t103317_ok,t103318_ok]
  decide +kernel
def t64113 : CertTree := (.dual 9999 [(625,p 0x2aa94730939439c81ce31a3082),(937,p 0x54f1ce60e1882)] [])
theorem t64113_ok : checkTreeNode 11 72 9 [2,0,1,4,8,6,0,0,7,3] [] [] t64113 = true := by
  decide +kernel
def t64112 : CertTree := (.conflictDup 0 2 8 10)
theorem t64112_ok : checkTreeNode 11 72 9 [2,8,1,4,0,6,0,0,7,3] [] [] t64112 = true := by
  decide +kernel
def t64111 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t64111_ok : checkTreeNode 11 72 9 [2,0,1,4,0,6,0,0,7,3] [8] [] t64111 = true := by
  decide +kernel
def t64110 : CertTree := (.branch false t103311 [(1,t103312),(4,t103313),(7,t103314)])
theorem t64110_ok : checkTreeNode 11 72 9 [2,0,1,4,0,6,7,0,8,3] [] [] t64110 = true := by
  dsimp only [t64110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103311_ok,t103312_ok,t103313_ok,t103314_ok]
  decide +kernel
def t64109 : CertTree := (.dual 10002 [(417,p 0x54a4a0524e25261e314818a3122082),(416,p 0x2a525029271e314818a3122082),(417,p 0x2a525029271a314818a3122082),(417,p 0x2a525025271a294814a3122082)] [])
theorem t64109_ok : checkTreeNode 11 72 9 [2,0,1,4,0,6,7,8,0,3] [] [] t64109 = true := by
  decide +kernel
def t64108 : CertTree := (.conflictDup 2 5 5 7)
theorem t64108_ok : checkTreeNode 11 72 9 [2,0,1,4,8,6,7,0,0,3] [] [] t64108 = true := by
  decide +kernel
def t64107 : CertTree := (.conflictDup 1 4 5 7)
theorem t64107_ok : checkTreeNode 11 72 9 [2,8,1,4,0,6,7,0,0,3] [] [] t64107 = true := by
  decide +kernel
def t64106 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t64106_ok : checkTreeNode 11 72 9 [2,0,1,4,0,6,7,0,0,3] [8] [] t64106 = true := by
  decide +kernel
def t33020 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t33020_ok : checkTreeNode 11 72 8 [2,0,1,4,0,0,0,7,6,3] [] [] t33020 = true := by
  decide +kernel
def t33019 : CertTree := (.branch false t64131 [(1,t64132),(4,t64133),(5,t64134),(7,t64135)])
theorem t33019_ok : checkTreeNode 11 72 8 [2,0,1,4,0,0,7,0,6,3] [] [] t33019 = true := by
  dsimp only [t33019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64131_ok,t64132_ok,t64133_ok,t64134_ok,t64135_ok]
  decide +kernel
def t33018 : CertTree := (.branch false t64126 [(1,t64127),(4,t64128),(6,t64129),(7,t64130)])
theorem t33018_ok : checkTreeNode 11 72 8 [2,0,1,4,0,7,0,0,6,3] [] [] t33018 = true := by
  dsimp only [t33018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64126_ok,t64127_ok,t64128_ok,t64129_ok,t64130_ok]
  decide +kernel
def t33017 : CertTree := (.dual 7 [(1,p 0x555447314318818c3162082)] [])
theorem t33017_ok : checkTreeNode 11 72 8 [2,0,1,4,7,0,0,0,6,3] [] [] t33017 = true := by
  decide +kernel
def t33016 : CertTree := (.conflictDup 0 2 8 10)
theorem t33016_ok : checkTreeNode 11 72 8 [2,7,1,4,0,0,0,0,6,3] [] [] t33016 = true := by
  decide +kernel
def t33015 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t33015_ok : checkTreeNode 11 72 8 [2,0,1,4,0,0,0,0,6,3] [7] [] t33015 = true := by
  decide +kernel
def t33014 : CertTree := (.branch false t64121 [(1,t64122),(4,t64123),(5,t64124),(7,t64125)])
theorem t33014_ok : checkTreeNode 11 72 8 [2,0,1,4,0,0,6,0,7,3] [] [] t33014 = true := by
  dsimp only [t33014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64121_ok,t64122_ok,t64123_ok,t64124_ok,t64125_ok]
  decide +kernel
def t33013 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t33013_ok : checkTreeNode 11 72 8 [2,0,1,4,0,0,6,7,0,3] [] [] t33013 = true := by
  decide +kernel
def t33012 : CertTree := (.branch false t64116 [(1,t64117),(4,t64118),(7,t64119),(8,t64120)])
theorem t33012_ok : checkTreeNode 11 72 8 [2,0,1,4,0,7,6,0,0,3] [] [] t33012 = true := by
  dsimp only [t33012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64116_ok,t64117_ok,t64118_ok,t64119_ok,t64120_ok]
  decide +kernel
def t33011 : CertTree := (.dual 9999 [(385,p 0xaaa520e44731439881cc3162882),(769,p 0x555290722398a18c4122082),(384,p 0x55525071e398a18c4122082)] [])
theorem t33011_ok : checkTreeNode 11 72 8 [2,0,1,4,7,0,6,0,0,3] [] [] t33011 = true := by
  decide +kernel
def t33010 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t33010_ok : checkTreeNode 11 72 8 [2,7,1,4,0,0,6,0,0,3] [] [] t33010 = true := by
  decide +kernel
def t33009 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t33009_ok : checkTreeNode 11 72 8 [2,0,1,4,0,0,6,0,0,3] [7] [] t33009 = true := by
  decide +kernel
def t33008 : CertTree := (.branch false t64111 [(1,t64112),(4,t64113),(6,t64114),(7,t64115)])
theorem t33008_ok : checkTreeNode 11 72 8 [2,0,1,4,0,6,0,0,7,3] [] [] t33008 = true := by
  dsimp only [t33008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64111_ok,t64112_ok,t64113_ok,t64114_ok,t64115_ok]
  decide +kernel
def t33007 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314818a3122082)] [])
theorem t33007_ok : checkTreeNode 11 72 8 [2,0,1,4,0,6,0,7,0,3] [] [] t33007 = true := by
  decide +kernel
def t33006 : CertTree := (.branch false t64106 [(1,t64107),(4,t64108),(7,t64109),(8,t64110)])
theorem t33006_ok : checkTreeNode 11 72 8 [2,0,1,4,0,6,7,0,0,3] [] [] t33006 = true := by
  dsimp only [t33006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64106_ok,t64107_ok,t64108_ok,t64109_ok,t64110_ok]
  decide +kernel
def t33005 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33005_ok : checkTreeNode 11 72 8 [2,0,1,4,7,6,0,0,0,3] [] [] t33005 = true := by
  decide +kernel
def t33004 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t33004_ok : checkTreeNode 11 72 8 [2,7,1,4,0,6,0,0,0,3] [] [] t33004 = true := by
  decide +kernel
def t33003 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t33003_ok : checkTreeNode 11 72 8 [2,0,1,4,0,6,0,0,0,3] [7] [] t33003 = true := by
  decide +kernel
def t14241 : CertTree := (.branch false t33015 [(1,t33016),(4,t33017),(5,t33018),(6,t33019),(7,t33020)])
theorem t14241_ok : checkTreeNode 11 72 7 [2,0,1,4,0,0,0,0,6,3] [] [] t14241 = true := by
  dsimp only [t14241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33015_ok,t33016_ok,t33017_ok,t33018_ok,t33019_ok,t33020_ok]
  decide +kernel
def t14240 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t14240_ok : checkTreeNode 11 72 7 [2,0,1,4,0,0,0,6,0,3] [] [] t14240 = true := by
  decide +kernel
def t14239 : CertTree := (.branch false t33009 [(1,t33010),(4,t33011),(5,t33012),(7,t33013),(8,t33014)])
theorem t14239_ok : checkTreeNode 11 72 7 [2,0,1,4,0,0,6,0,0,3] [] [] t14239 = true := by
  dsimp only [t14239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33009_ok,t33010_ok,t33011_ok,t33012_ok,t33013_ok,t33014_ok]
  decide +kernel
def t14238 : CertTree := (.branch false t33003 [(1,t33004),(4,t33005),(6,t33006),(7,t33007),(8,t33008)])
theorem t14238_ok : checkTreeNode 11 72 7 [2,0,1,4,0,6,0,0,0,3] [] [] t14238 = true := by
  dsimp only [t14238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33003_ok,t33004_ok,t33005_ok,t33006_ok,t33007_ok,t33008_ok]
  decide +kernel
def t14237 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t14237_ok : checkTreeNode 11 72 7 [2,0,1,4,6,0,0,0,0,3] [] [] t14237 = true := by
  decide +kernel
def t14236 : CertTree := (.dual 10001 [(1429,p 0x55544f1cc50a520528c2944),(2142,p 0x2a89e318c),(2143,p 0x89e318c)] [])
theorem t14236_ok : checkTreeNode 11 72 7 [2,6,1,4,0,0,0,0,0,3] [] [] t14236 = true := by
  decide +kernel
def t14235 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t14235_ok : checkTreeNode 11 72 7 [2,0,1,4,0,0,0,0,0,3] [6] [] t14235 = true := by
  decide +kernel
def t4674 : CertTree := (.branch false t14235 [(1,t14236),(4,t14237),(5,t14238),(6,t14239),(7,t14240),(8,t14241)])
theorem t4674_ok : checkTreeNode 11 72 6 [2,0,1,4,0,0,0,0,0,3] [] [] t4674 = true := by
  dsimp only [t4674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14235_ok,t14236_ok,t14237_ok,t14238_ok,t14239_ok,t14240_ok,t14241_ok]
  decide +kernel
def t1178 : CertTree := (.advance 2 4 t4674)
theorem t1178_ok : checkTreeNode 11 72 5 [2,0,1,4,0,0,0,0,0,3] [] [] t1178 = true := by
  dsimp only [t1178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4674_ok]
  decide +kernel
def t1177 : CertTree := (.dual 10 [(1,p 0x2aaa279a58a41842082102),(1,p 0x2a8a279a48841842082102),(4,p 0x9a279a294a)] [])
theorem t1177_ok : checkTreeNode 11 72 5 [2,4,1,0,0,0,0,0,0,3] [] [] t1177 = true := by
  decide +kernel
end Pure11L72
