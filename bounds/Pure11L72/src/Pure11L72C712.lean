import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228941 : CertTree := (.conflictDup 1 4 7 10)
theorem t228941_ok : checkTreeNode 11 72 17 [1,9,4,8,7,11,6,16,2,3] [] [] t228941 = true := by
  decide +kernel
def t228940 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228940_ok : checkTreeNode 11 72 17 [1,9,4,8,7,11,6,0,2,3] [16] [] t228940 = true := by
  decide +kernel
def t226654 : CertTree := (.branch false t228940 [(7,t228941)])
theorem t226654_ok : checkTreeNode 11 72 16 [1,9,4,8,7,11,6,0,2,3] [] [] t226654 = true := by
  dsimp only [t226654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228940_ok,t228941_ok]
  decide +kernel
def t226653 : CertTree := (.conflictDup 4 6 7 9)
theorem t226653_ok : checkTreeNode 11 72 16 [1,8,4,14,7,10,6,15,2,3] [11] [] t226653 = true := by
  decide +kernel
def t226652 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226652_ok : checkTreeNode 11 72 16 [1,8,4,14,7,10,6,0,2,3] [15,11] [] t226652 = true := by
  decide +kernel
def t226651 : CertTree := (.conflictDup 0 4 7 10)
theorem t226651_ok : checkTreeNode 11 72 16 [1,8,4,7,14,10,6,15,2,3] [] [] t226651 = true := by
  decide +kernel
def t226650 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t226650_ok : checkTreeNode 11 72 16 [1,8,4,7,14,10,6,0,2,3] [15] [] t226650 = true := by
  decide +kernel
def t226649 : CertTree := (.conflictDup 1 4 7 10)
theorem t226649_ok : checkTreeNode 11 72 16 [1,7,4,9,14,10,6,15,2,3] [] [] t226649 = true := by
  decide +kernel
def t226648 : CertTree := (.dual 1 [] [])
theorem t226648_ok : checkTreeNode 11 72 16 [1,7,4,9,14,10,6,0,2,3] [15] [] t226648 = true := by
  decide +kernel
def t222191 : CertTree := (.advance 3 5 t226654)
theorem t222191_ok : checkTreeNode 11 72 15 [1,9,4,8,7,11,6,0,2,3] [] [] t222191 = true := by
  dsimp only [t222191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226654_ok]
  decide +kernel
def t222190 : CertTree := (.conflictDup 5 7 7 9)
theorem t222190_ok : checkTreeNode 11 72 15 [1,8,4,0,7,10,6,14,2,3] [11] [] t222190 = true := by
  decide +kernel
def t222189 : CertTree := (.branch false t226652 [(7,t226653)])
theorem t222189_ok : checkTreeNode 11 72 15 [1,8,4,14,7,10,6,0,2,3] [11] [] t222189 = true := by
  dsimp only [t222189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226652_ok,t226653_ok]
  decide +kernel
def t222188 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222188_ok : checkTreeNode 11 72 15 [1,8,4,0,7,10,6,0,2,3] [14,11] [] t222188 = true := by
  decide +kernel
def t222187 : CertTree := (.conflictDup 1 4 7 10)
theorem t222187_ok : checkTreeNode 11 72 15 [1,8,4,7,0,10,6,14,2,3] [] [] t222187 = true := by
  decide +kernel
def t222186 : CertTree := (.branch false t226650 [(7,t226651)])
theorem t222186_ok : checkTreeNode 11 72 15 [1,8,4,7,14,10,6,0,2,3] [] [] t222186 = true := by
  dsimp only [t222186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226650_ok,t226651_ok]
  decide +kernel
def t222185 : CertTree := (.dual 5 [(1,p 0x2a4a0e3462902946)] [])
theorem t222185_ok : checkTreeNode 11 72 15 [1,8,4,7,0,10,6,0,2,3] [14] [] t222185 = true := by
  decide +kernel
def t222184 : CertTree := (.conflictDup 1 4 7 10)
theorem t222184_ok : checkTreeNode 11 72 15 [1,8,4,7,10,0,6,14,2,3] [] [] t222184 = true := by
  decide +kernel
def t222183 : CertTree := (.conflictDup 0 4 5 7)
theorem t222183_ok : checkTreeNode 11 72 15 [1,8,4,7,10,14,6,0,2,3] [] [] t222183 = true := by
  decide +kernel
def t222182 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t222182_ok : checkTreeNode 11 72 15 [1,8,4,7,10,0,6,0,2,3] [14] [] t222182 = true := by
  decide +kernel
def t222181 : CertTree := (.conflictDup 4 6 7 10)
theorem t222181_ok : checkTreeNode 11 72 15 [1,7,4,0,9,10,6,14,2,3] [13] [] t222181 = true := by
  decide +kernel
def t222180 : CertTree := (.conflictDup 1 4 4 7)
theorem t222180_ok : checkTreeNode 11 72 15 [1,7,4,14,9,10,6,0,2,3] [13] [] t222180 = true := by
  decide +kernel
def t222179 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222179_ok : checkTreeNode 11 72 15 [1,7,4,0,9,10,6,0,2,3] [14,13] [] t222179 = true := by
  decide +kernel
def t222178 : CertTree := (.conflictDup 5 7 7 9)
theorem t222178_ok : checkTreeNode 11 72 15 [1,7,4,9,0,10,6,14,2,3] [] [] t222178 = true := by
  decide +kernel
def t222177 : CertTree := (.branch false t226648 [(7,t226649)])
theorem t222177_ok : checkTreeNode 11 72 15 [1,7,4,9,14,10,6,0,2,3] [] [] t222177 = true := by
  dsimp only [t222177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226648_ok,t226649_ok]
  decide +kernel
def t222176 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222176_ok : checkTreeNode 11 72 15 [1,7,4,9,0,10,6,0,2,3] [14] [] t222176 = true := by
  decide +kernel
def t222175 : CertTree := (.conflictDup 3 5 7 10)
theorem t222175_ok : checkTreeNode 11 72 15 [1,7,4,9,10,0,6,14,2,3] [] [] t222175 = true := by
  decide +kernel
def t222174 : CertTree := (.conflictDup 1 4 5 7)
theorem t222174_ok : checkTreeNode 11 72 15 [1,7,4,9,10,14,6,0,2,3] [] [] t222174 = true := by
  decide +kernel
def t222173 : CertTree := (.dual 1 [] [])
theorem t222173_ok : checkTreeNode 11 72 15 [1,7,4,9,10,0,6,0,2,3] [14] [] t222173 = true := by
  decide +kernel
def t211810 : CertTree := (.advance 0 3 t222191)
theorem t211810_ok : checkTreeNode 11 72 14 [1,9,4,8,7,11,6,0,2,3] [] [] t211810 = true := by
  dsimp only [t211810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222191_ok]
  decide +kernel
def t211809 : CertTree := (.branch false t222188 [(3,t222189),(7,t222190)])
theorem t211809_ok : checkTreeNode 11 72 14 [1,8,4,0,7,10,6,0,2,3] [11] [] t211809 = true := by
  dsimp only [t211809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222188_ok,t222189_ok,t222190_ok]
  decide +kernel
def t211808 : CertTree := (.branch false t222185 [(4,t222186),(7,t222187)])
theorem t211808_ok : checkTreeNode 11 72 14 [1,8,4,7,0,10,6,0,2,3] [] [] t211808 = true := by
  dsimp only [t211808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222185_ok,t222186_ok,t222187_ok]
  decide +kernel
def t211807 : CertTree := (.branch false t222182 [(5,t222183),(7,t222184)])
theorem t211807_ok : checkTreeNode 11 72 14 [1,8,4,7,10,0,6,0,2,3] [] [] t211807 = true := by
  dsimp only [t211807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222182_ok,t222183_ok,t222184_ok]
  decide +kernel
def t211806 : CertTree := (.conflictDup 5 7 7 9)
theorem t211806_ok : checkTreeNode 11 72 14 [1,7,4,0,10,9,6,13,2,3] [] [] t211806 = true := by
  decide +kernel
def t211805 : CertTree := (.conflictDup 0 4 4 7)
theorem t211805_ok : checkTreeNode 11 72 14 [1,7,4,13,10,9,6,0,2,3] [] [] t211805 = true := by
  decide +kernel
def t211804 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211804_ok : checkTreeNode 11 72 14 [1,7,4,0,10,9,6,0,2,3] [13] [] t211804 = true := by
  decide +kernel
def t211803 : CertTree := (.conflictDup 5 7 7 9)
theorem t211803_ok : checkTreeNode 11 72 14 [1,7,4,10,0,9,6,13,2,3] [] [] t211803 = true := by
  decide +kernel
def t211802 : CertTree := (.conflictDup 0 4 4 6)
theorem t211802_ok : checkTreeNode 11 72 14 [1,7,4,10,13,9,6,0,2,3] [] [] t211802 = true := by
  decide +kernel
def t211801 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t211801_ok : checkTreeNode 11 72 14 [1,7,4,10,0,9,6,0,2,3] [13] [] t211801 = true := by
  decide +kernel
def t211800 : CertTree := (.conflictDup 4 6 6 8)
theorem t211800_ok : checkTreeNode 11 72 14 [1,7,4,0,9,10,6,13,2,3] [] [] t211800 = true := by
  decide +kernel
def t211799 : CertTree := (.conflictDup 0 4 4 7)
theorem t211799_ok : checkTreeNode 11 72 14 [1,7,4,13,9,10,6,0,2,3] [] [] t211799 = true := by
  decide +kernel
def t211798 : CertTree := (.branch false t222179 [(3,t222180),(7,t222181)])
theorem t211798_ok : checkTreeNode 11 72 14 [1,7,4,0,9,10,6,0,2,3] [13] [] t211798 = true := by
  dsimp only [t211798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222179_ok,t222180_ok,t222181_ok]
  decide +kernel
def t211797 : CertTree := (.conflictDup 1 4 6 9)
theorem t211797_ok : checkTreeNode 11 72 14 [1,7,4,10,9,0,6,13,2,3] [] [] t211797 = true := by
  decide +kernel
def t211796 : CertTree := (.conflictDup 3 5 5 7)
theorem t211796_ok : checkTreeNode 11 72 14 [1,7,4,10,9,13,6,0,2,3] [] [] t211796 = true := by
  decide +kernel
def t211795 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t211795_ok : checkTreeNode 11 72 14 [1,7,4,10,9,0,6,0,2,3] [13] [] t211795 = true := by
  decide +kernel
def t211794 : CertTree := (.branch false t222176 [(4,t222177),(7,t222178)])
theorem t211794_ok : checkTreeNode 11 72 14 [1,7,4,9,0,10,6,0,2,3] [] [] t211794 = true := by
  dsimp only [t211794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222176_ok,t222177_ok,t222178_ok]
  decide +kernel
def t211793 : CertTree := (.branch false t222173 [(5,t222174),(7,t222175)])
theorem t211793_ok : checkTreeNode 11 72 14 [1,7,4,9,10,0,6,0,2,3] [] [] t211793 = true := by
  dsimp only [t211793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222173_ok,t222174_ok,t222175_ok]
  decide +kernel
def t191276 : CertTree := (.conflictDup 3 5 5 8)
theorem t191276_ok : checkTreeNode 11 72 13 [1,0,4,10,12,7,9,6,2,3] [] [] t191276 = true := by
  decide +kernel
def t191275 : CertTree := (.conflictDup 0 3 6 9)
theorem t191275_ok : checkTreeNode 11 72 13 [1,12,4,10,0,7,9,6,2,3] [] [] t191275 = true := by
  decide +kernel
def t191274 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191274_ok : checkTreeNode 11 72 13 [1,0,4,10,0,7,9,6,2,3] [12] [] t191274 = true := by
  decide +kernel
def t191273 : CertTree := (.conflictDup 2 5 6 10)
theorem t191273_ok : checkTreeNode 11 72 13 [1,0,4,10,9,7,12,6,2,3] [] [] t191273 = true := by
  decide +kernel
def t191272 : CertTree := (.conflictDup 1 3 4 6)
theorem t191272_ok : checkTreeNode 11 72 13 [1,12,4,10,9,7,0,6,2,3] [] [] t191272 = true := by
  decide +kernel
def t191271 : CertTree := (.dual 10002 [(417,p 0x1524e6122082),(625,p 0x1520e60e1882),(833,p 0x24e70e1882),(417,p 0x20e70e1882)] [])
theorem t191271_ok : checkTreeNode 11 72 13 [1,0,4,10,9,7,0,6,2,3] [12] [] t191271 = true := by
  decide +kernel
def t191270 : CertTree := (.conflictDup 3 5 6 10)
theorem t191270_ok : checkTreeNode 11 72 13 [1,0,4,9,12,7,10,6,2,3] [] [] t191270 = true := by
  decide +kernel
def t191269 : CertTree := (.conflictDup 1 3 6 8)
theorem t191269_ok : checkTreeNode 11 72 13 [1,12,4,9,0,7,10,6,2,3] [] [] t191269 = true := by
  decide +kernel
def t191268 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191268_ok : checkTreeNode 11 72 13 [1,0,4,9,0,7,10,6,2,3] [12] [] t191268 = true := by
  decide +kernel
def t191267 : CertTree := (.conflictDup 2 5 6 10)
theorem t191267_ok : checkTreeNode 11 72 13 [1,0,4,9,10,7,12,6,2,3] [] [] t191267 = true := by
  decide +kernel
def t191266 : CertTree := (.conflictDup 0 3 4 6)
theorem t191266_ok : checkTreeNode 11 72 13 [1,12,4,9,10,7,0,6,2,3] [] [] t191266 = true := by
  decide +kernel
def t191265 : CertTree := (.dual 10002 [(833,p 0x1524e6122082),(834,p 0x1320e6122082)] [])
theorem t191265_ok : checkTreeNode 11 72 13 [1,0,4,9,10,7,0,6,2,3] [12] [] t191265 = true := by
  decide +kernel
def t191264 : CertTree := (.conflictDup 2 5 5 7)
theorem t191264_ok : checkTreeNode 11 72 13 [1,0,4,10,7,9,12,6,2,3] [] [] t191264 = true := by
  decide +kernel
def t191263 : CertTree := (.conflictDup 1 3 4 6)
theorem t191263_ok : checkTreeNode 11 72 13 [1,12,4,10,7,9,0,6,2,3] [] [] t191263 = true := by
  decide +kernel
def t191262 : CertTree := (.dual 10002 [(417,p 0x1524e6122082),(625,p 0x1520e60e1882),(833,p 0x24e70e1882),(417,p 0x20e70e1882)] [])
theorem t191262_ok : checkTreeNode 11 72 13 [1,0,4,10,7,9,0,6,2,3] [12] [] t191262 = true := by
  decide +kernel
def t191261 : CertTree := (.conflictDup 2 5 6 9)
theorem t191261_ok : checkTreeNode 11 72 13 [1,0,4,9,7,10,12,6,2,3] [] [] t191261 = true := by
  decide +kernel
def t191260 : CertTree := (.conflictDup 0 3 4 6)
theorem t191260_ok : checkTreeNode 11 72 13 [1,12,4,9,7,10,0,6,2,3] [] [] t191260 = true := by
  decide +kernel
def t191259 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191259_ok : checkTreeNode 11 72 13 [1,0,4,9,7,10,0,6,2,3] [12] [] t191259 = true := by
  decide +kernel
def t191258 : CertTree := (.advance 1 3 t211810)
theorem t191258_ok : checkTreeNode 11 72 13 [1,9,4,8,7,11,6,0,2,3] [] [] t191258 = true := by
  dsimp only [t191258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211810_ok]
  decide +kernel
def t191257 : CertTree := (.advance 0 3 t211809)
theorem t191257_ok : checkTreeNode 11 72 13 [1,8,4,0,7,10,6,0,2,3] [11] [] t191257 = true := by
  dsimp only [t191257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211809_ok]
  decide +kernel
def t191256 : CertTree := (.conflictDup 3 5 6 10)
theorem t191256_ok : checkTreeNode 11 72 13 [1,0,4,7,12,9,6,8,2,3] [] [] t191256 = true := by
  decide +kernel
def t191255 : CertTree := (.conflictDup 0 2 7 10)
theorem t191255_ok : checkTreeNode 11 72 13 [1,12,4,7,0,9,6,8,2,3] [] [] t191255 = true := by
  decide +kernel
def t191254 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191254_ok : checkTreeNode 11 72 13 [1,0,4,7,0,9,6,8,2,3] [12] [] t191254 = true := by
  decide +kernel
def t191253 : CertTree := (.conflictDup 0 3 7 9)
theorem t191253_ok : checkTreeNode 11 72 13 [1,9,4,7,8,0,6,12,2,3] [] [] t191253 = true := by
  decide +kernel
def t191252 : CertTree := (.conflictDup 1 4 4 6)
theorem t191252_ok : checkTreeNode 11 72 13 [1,9,4,7,8,12,6,0,2,3] [] [] t191252 = true := by
  decide +kernel
def t191251 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191251_ok : checkTreeNode 11 72 13 [1,9,4,7,8,0,6,0,2,3] [12] [] t191251 = true := by
  decide +kernel
def t191250 : CertTree := (.advance 0 3 t211808)
theorem t191250_ok : checkTreeNode 11 72 13 [1,8,4,7,0,10,6,0,2,3] [] [] t191250 = true := by
  dsimp only [t191250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211808_ok]
  decide +kernel
def t191249 : CertTree := (.advance 0 3 t211807)
theorem t191249_ok : checkTreeNode 11 72 13 [1,8,4,7,10,0,6,0,2,3] [] [] t191249 = true := by
  dsimp only [t191249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211807_ok]
  decide +kernel
def t191248 : CertTree := (.branch false t211804 [(3,t211805),(7,t211806)])
theorem t191248_ok : checkTreeNode 11 72 13 [1,7,4,0,10,9,6,0,2,3] [] [] t191248 = true := by
  dsimp only [t191248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211804_ok,t211805_ok,t211806_ok]
  decide +kernel
def t191247 : CertTree := (.branch false t211801 [(4,t211802),(7,t211803)])
theorem t191247_ok : checkTreeNode 11 72 13 [1,7,4,10,0,9,6,0,2,3] [] [] t191247 = true := by
  dsimp only [t191247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211801_ok,t211802_ok,t211803_ok]
  decide +kernel
def t191246 : CertTree := (.branch false t211798 [(3,t211799),(7,t211800)])
theorem t191246_ok : checkTreeNode 11 72 13 [1,7,4,0,9,10,6,0,2,3] [] [] t191246 = true := by
  dsimp only [t191246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211798_ok,t211799_ok,t211800_ok]
  decide +kernel
def t191245 : CertTree := (.branch false t211795 [(5,t211796),(7,t211797)])
theorem t191245_ok : checkTreeNode 11 72 13 [1,7,4,10,9,0,6,0,2,3] [] [] t191245 = true := by
  dsimp only [t191245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211795_ok,t211796_ok,t211797_ok]
  decide +kernel
def t191244 : CertTree := (.advance 2 4 t211794)
theorem t191244_ok : checkTreeNode 11 72 13 [1,7,4,9,0,10,6,0,2,3] [] [] t191244 = true := by
  dsimp only [t191244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211794_ok]
  decide +kernel
def t191243 : CertTree := (.advance 2 4 t211793)
theorem t191243_ok : checkTreeNode 11 72 13 [1,7,4,9,10,0,6,0,2,3] [] [] t191243 = true := by
  dsimp only [t191243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211793_ok]
  decide +kernel
def t161755 : CertTree := (.branch false t191274 [(1,t191275),(4,t191276)])
theorem t161755_ok : checkTreeNode 11 72 12 [1,0,4,10,0,7,9,6,2,3] [] [] t161755 = true := by
  dsimp only [t161755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191274_ok,t191275_ok,t191276_ok]
  decide +kernel
def t161754 : CertTree := (.branch false t191271 [(1,t191272),(6,t191273)])
theorem t161754_ok : checkTreeNode 11 72 12 [1,0,4,10,9,7,0,6,2,3] [] [] t161754 = true := by
  dsimp only [t161754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191271_ok,t191272_ok,t191273_ok]
  decide +kernel
def t161753 : CertTree := (.branch false t191268 [(1,t191269),(4,t191270)])
theorem t161753_ok : checkTreeNode 11 72 12 [1,0,4,9,0,7,10,6,2,3] [] [] t161753 = true := by
  dsimp only [t161753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191268_ok,t191269_ok,t191270_ok]
  decide +kernel
def t161752 : CertTree := (.branch false t191265 [(1,t191266),(6,t191267)])
theorem t161752_ok : checkTreeNode 11 72 12 [1,0,4,9,10,7,0,6,2,3] [] [] t161752 = true := by
  dsimp only [t161752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191265_ok,t191266_ok,t191267_ok]
  decide +kernel
def t161751 : CertTree := (.branch false t191262 [(1,t191263),(6,t191264)])
theorem t161751_ok : checkTreeNode 11 72 12 [1,0,4,10,7,9,0,6,2,3] [] [] t161751 = true := by
  dsimp only [t161751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191262_ok,t191263_ok,t191264_ok]
  decide +kernel
def t161750 : CertTree := (.branch false t191259 [(1,t191260),(6,t191261)])
theorem t161750_ok : checkTreeNode 11 72 12 [1,0,4,9,7,10,0,6,2,3] [] [] t161750 = true := by
  dsimp only [t161750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191259_ok,t191260_ok,t191261_ok]
  decide +kernel
def t161749 : CertTree := (.conflictDup 1 3 7 9)
theorem t161749_ok : checkTreeNode 11 72 12 [1,9,4,8,7,0,6,11,2,3] [] [] t161749 = true := by
  decide +kernel
def t161748 : CertTree := (.advance 2 4 t191258)
theorem t161748_ok : checkTreeNode 11 72 12 [1,9,4,8,7,11,6,0,2,3] [] [] t161748 = true := by
  dsimp only [t161748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191258_ok]
  decide +kernel
def t161747 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161747_ok : checkTreeNode 11 72 12 [1,9,4,8,7,0,6,0,2,3] [11] [] t161747 = true := by
  decide +kernel
def t161746 : CertTree := (.conflictDup 5 7 7 10)
theorem t161746_ok : checkTreeNode 11 72 12 [1,8,4,0,7,10,6,11,2,3] [] [] t161746 = true := by
  decide +kernel
def t161745 : CertTree := (.conflictDup 1 4 4 7)
theorem t161745_ok : checkTreeNode 11 72 12 [1,8,4,11,7,10,6,0,2,3] [] [] t161745 = true := by
  decide +kernel
def t161744 : CertTree := (.advance 1 3 t191257)
theorem t161744_ok : checkTreeNode 11 72 12 [1,8,4,0,7,10,6,0,2,3] [11] [] t161744 = true := by
  dsimp only [t161744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191257_ok]
  decide +kernel
def t161743 : CertTree := (.conflictDup 0 3 7 9)
theorem t161743_ok : checkTreeNode 11 72 12 [1,8,4,10,7,0,6,11,2,3] [] [] t161743 = true := by
  decide +kernel
def t161742 : CertTree := (.conflictDup 3 5 5 7)
theorem t161742_ok : checkTreeNode 11 72 12 [1,8,4,10,7,11,6,0,2,3] [] [] t161742 = true := by
  decide +kernel
def t161741 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161741_ok : checkTreeNode 11 72 12 [1,8,4,10,7,0,6,0,2,3] [11] [] t161741 = true := by
  decide +kernel
def t161740 : CertTree := (.branch false t191254 [(1,t191255),(4,t191256)])
theorem t161740_ok : checkTreeNode 11 72 12 [1,0,4,7,0,9,6,8,2,3] [] [] t161740 = true := by
  dsimp only [t161740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191254_ok,t191255_ok,t191256_ok]
  decide +kernel
def t161739 : CertTree := (.branch false t191251 [(5,t191252),(7,t191253)])
theorem t161739_ok : checkTreeNode 11 72 12 [1,9,4,7,8,0,6,0,2,3] [] [] t161739 = true := by
  dsimp only [t161739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191251_ok,t191252_ok,t191253_ok]
  decide +kernel
def t161738 : CertTree := (.advance 1 3 t191250)
theorem t161738_ok : checkTreeNode 11 72 12 [1,8,4,7,0,10,6,0,2,3] [] [] t161738 = true := by
  dsimp only [t161738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191250_ok]
  decide +kernel
def t161737 : CertTree := (.advance 1 3 t191249)
theorem t161737_ok : checkTreeNode 11 72 12 [1,8,4,7,10,0,6,0,2,3] [] [] t161737 = true := by
  dsimp only [t161737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191249_ok]
  decide +kernel
def t161736 : CertTree := (.advance 0 3 t191248)
theorem t161736_ok : checkTreeNode 11 72 12 [1,7,4,0,10,9,6,0,2,3] [] [] t161736 = true := by
  dsimp only [t161736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191248_ok]
  decide +kernel
def t161735 : CertTree := (.advance 0 3 t191247)
theorem t161735_ok : checkTreeNode 11 72 12 [1,7,4,10,0,9,6,0,2,3] [] [] t161735 = true := by
  dsimp only [t161735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191247_ok]
  decide +kernel
def t161734 : CertTree := (.advance 0 3 t191246)
theorem t161734_ok : checkTreeNode 11 72 12 [1,7,4,0,9,10,6,0,2,3] [] [] t161734 = true := by
  dsimp only [t161734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191246_ok]
  decide +kernel
def t161733 : CertTree := (.advance 0 3 t191245)
theorem t161733_ok : checkTreeNode 11 72 12 [1,7,4,10,9,0,6,0,2,3] [] [] t161733 = true := by
  dsimp only [t161733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191245_ok]
  decide +kernel
def t161732 : CertTree := (.advance 0 3 t191244)
theorem t161732_ok : checkTreeNode 11 72 12 [1,7,4,9,0,10,6,0,2,3] [] [] t161732 = true := by
  dsimp only [t161732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191244_ok]
  decide +kernel
def t161731 : CertTree := (.advance 0 3 t191243)
theorem t161731_ok : checkTreeNode 11 72 12 [1,7,4,9,10,0,6,0,2,3] [] [] t161731 = true := by
  dsimp only [t161731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191243_ok]
  decide +kernel
def t125521 : CertTree := (.conflictDup 4 6 6 9)
theorem t125521_ok : checkTreeNode 11 72 11 [1,0,4,0,10,7,9,6,2,3] [] [] t125521 = true := by
  decide +kernel
def t125520 : CertTree := (.advance 7 10 t161755)
theorem t125520_ok : checkTreeNode 11 72 11 [1,0,4,10,0,7,9,6,2,3] [] [] t125520 = true := by
  dsimp only [t125520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161755_ok]
  decide +kernel
def t125519 : CertTree := (.conflictDup 0 2 7 10)
theorem t125519_ok : checkTreeNode 11 72 11 [1,10,4,0,0,7,9,6,2,3] [] [] t125519 = true := by
  decide +kernel
def t125518 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t125518_ok : checkTreeNode 11 72 11 [1,0,4,0,0,7,9,6,2,3] [10] [] t125518 = true := by
  decide +kernel
def t125517 : CertTree := (.conflictDup 4 6 6 8)
theorem t125517_ok : checkTreeNode 11 72 11 [1,0,4,0,9,7,10,6,2,3] [] [] t125517 = true := by
  decide +kernel
def t125516 : CertTree := (.advance 7 10 t161754)
theorem t125516_ok : checkTreeNode 11 72 11 [1,0,4,10,9,7,0,6,2,3] [] [] t125516 = true := by
  dsimp only [t125516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161754_ok]
  decide +kernel
def t125515 : CertTree := (.conflictDup 0 2 7 10)
theorem t125515_ok : checkTreeNode 11 72 11 [1,10,4,0,9,7,0,6,2,3] [] [] t125515 = true := by
  decide +kernel
def t125514 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t125514_ok : checkTreeNode 11 72 11 [1,0,4,0,9,7,0,6,2,3] [10] [] t125514 = true := by
  decide +kernel
def t125513 : CertTree := (.advance 7 10 t161753)
theorem t125513_ok : checkTreeNode 11 72 11 [1,0,4,9,0,7,10,6,2,3] [] [] t125513 = true := by
  dsimp only [t125513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161753_ok]
  decide +kernel
def t125512 : CertTree := (.advance 7 10 t161752)
theorem t125512_ok : checkTreeNode 11 72 11 [1,0,4,9,10,7,0,6,2,3] [] [] t125512 = true := by
  dsimp only [t125512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161752_ok]
  decide +kernel
def t125511 : CertTree := (.conflictDup 0 2 7 10)
theorem t125511_ok : checkTreeNode 11 72 11 [1,10,4,9,0,7,0,6,2,3] [] [] t125511 = true := by
  decide +kernel
def t125510 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t125510_ok : checkTreeNode 11 72 11 [1,0,4,9,0,7,0,6,2,3] [10] [] t125510 = true := by
  decide +kernel
def t125509 : CertTree := (.conflictDup 4 6 6 9)
theorem t125509_ok : checkTreeNode 11 72 11 [1,0,4,0,7,10,9,6,2,3] [] [] t125509 = true := by
  decide +kernel
def t125508 : CertTree := (.conflictDup 3 5 6 9)
theorem t125508_ok : checkTreeNode 11 72 11 [1,0,4,10,7,0,9,6,2,3] [] [] t125508 = true := by
  decide +kernel
def t125507 : CertTree := (.conflictDup 0 2 7 10)
theorem t125507_ok : checkTreeNode 11 72 11 [1,10,4,0,7,0,9,6,2,3] [] [] t125507 = true := by
  decide +kernel
def t125506 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t125506_ok : checkTreeNode 11 72 11 [1,0,4,0,7,0,9,6,2,3] [10] [] t125506 = true := by
  decide +kernel
def t125505 : CertTree := (.conflictDup 4 6 6 8)
theorem t125505_ok : checkTreeNode 11 72 11 [1,0,4,0,7,9,10,6,2,3] [] [] t125505 = true := by
  decide +kernel
def t125504 : CertTree := (.advance 7 10 t161751)
theorem t125504_ok : checkTreeNode 11 72 11 [1,0,4,10,7,9,0,6,2,3] [] [] t125504 = true := by
  dsimp only [t125504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161751_ok]
  decide +kernel
def t125503 : CertTree := (.conflictDup 0 2 7 10)
theorem t125503_ok : checkTreeNode 11 72 11 [1,10,4,0,7,9,0,6,2,3] [] [] t125503 = true := by
  decide +kernel
def t125502 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t125502_ok : checkTreeNode 11 72 11 [1,0,4,0,7,9,0,6,2,3] [10] [] t125502 = true := by
  decide +kernel
def t125501 : CertTree := (.conflictDup 3 5 6 8)
theorem t125501_ok : checkTreeNode 11 72 11 [1,0,4,9,7,0,10,6,2,3] [] [] t125501 = true := by
  decide +kernel
def t125500 : CertTree := (.advance 7 10 t161750)
theorem t125500_ok : checkTreeNode 11 72 11 [1,0,4,9,7,10,0,6,2,3] [] [] t125500 = true := by
  dsimp only [t125500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161750_ok]
  decide +kernel
def t125499 : CertTree := (.conflictDup 0 2 7 10)
theorem t125499_ok : checkTreeNode 11 72 11 [1,10,4,9,7,0,0,6,2,3] [] [] t125499 = true := by
  decide +kernel
def t125498 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t125498_ok : checkTreeNode 11 72 11 [1,0,4,9,7,0,0,6,2,3] [10] [] t125498 = true := by
  decide +kernel
def t125497 : CertTree := (.conflictDup 4 6 7 10)
theorem t125497_ok : checkTreeNode 11 72 11 [1,0,4,0,8,7,6,10,2,3] [9] [] t125497 = true := by
  decide +kernel
def t125496 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125496_ok : checkTreeNode 11 72 11 [1,0,4,10,8,7,6,0,2,3] [9] [] t125496 = true := by
  decide +kernel
def t125495 : CertTree := (.conflictDup 0 3 4 6)
theorem t125495_ok : checkTreeNode 11 72 11 [1,10,4,0,8,7,6,0,2,3] [9] [] t125495 = true := by
  decide +kernel
def t125494 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t125494_ok : checkTreeNode 11 72 11 [1,0,4,0,8,7,6,0,2,3] [10,9] [] t125494 = true := by
  decide +kernel
def t125493 : CertTree := (.conflictDup 4 6 6 9)
theorem t125493_ok : checkTreeNode 11 72 11 [1,0,4,8,10,7,6,9,2,3] [] [] t125493 = true := by
  decide +kernel
def t125492 : CertTree := (.conflictDup 1 3 7 10)
theorem t125492_ok : checkTreeNode 11 72 11 [1,10,4,8,0,7,6,9,2,3] [] [] t125492 = true := by
  decide +kernel
def t125491 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125491_ok : checkTreeNode 11 72 11 [1,0,4,8,0,7,6,9,2,3] [10] [] t125491 = true := by
  decide +kernel
def t125490 : CertTree := (.conflictDup 2 4 7 9)
theorem t125490_ok : checkTreeNode 11 72 11 [1,0,4,8,9,7,6,10,2,3] [] [] t125490 = true := by
  decide +kernel
def t125489 : CertTree := (.conflictDup 1 4 4 7)
theorem t125489_ok : checkTreeNode 11 72 11 [1,10,4,8,9,7,6,0,2,3] [] [] t125489 = true := by
  decide +kernel
def t125488 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125488_ok : checkTreeNode 11 72 11 [1,0,4,8,9,7,6,0,2,3] [10] [] t125488 = true := by
  decide +kernel
def t125487 : CertTree := (.conflictDup 4 6 7 10)
theorem t125487_ok : checkTreeNode 11 72 11 [1,0,4,9,7,8,6,10,2,3] [] [] t125487 = true := by
  decide +kernel
def t125486 : CertTree := (.conflictDup 1 3 5 7)
theorem t125486_ok : checkTreeNode 11 72 11 [1,10,4,9,7,8,6,0,2,3] [] [] t125486 = true := by
  decide +kernel
def t125485 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125485_ok : checkTreeNode 11 72 11 [1,0,4,9,7,8,6,0,2,3] [10] [] t125485 = true := by
  decide +kernel
def t125484 : CertTree := (.conflictDup 4 6 7 10)
theorem t125484_ok : checkTreeNode 11 72 11 [1,0,4,0,7,8,6,10,2,3] [9] [] t125484 = true := by
  decide +kernel
def t125483 : CertTree := (.conflictDup 2 4 5 7)
theorem t125483_ok : checkTreeNode 11 72 11 [1,0,4,10,7,8,6,0,2,3] [9] [] t125483 = true := by
  decide +kernel
def t125482 : CertTree := (.conflictDup 1 3 5 7)
theorem t125482_ok : checkTreeNode 11 72 11 [1,10,4,0,7,8,6,0,2,3] [9] [] t125482 = true := by
  decide +kernel
def t125481 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t125481_ok : checkTreeNode 11 72 11 [1,0,4,0,7,8,6,0,2,3] [10,9] [] t125481 = true := by
  decide +kernel
def t125480 : CertTree := (.branch false t161747 [(5,t161748),(7,t161749)])
theorem t125480_ok : checkTreeNode 11 72 11 [1,9,4,8,7,0,6,0,2,3] [] [] t125480 = true := by
  dsimp only [t125480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161747_ok,t161748_ok,t161749_ok]
  decide +kernel
def t125479 : CertTree := (.conflictDup 1 3 7 9)
theorem t125479_ok : checkTreeNode 11 72 11 [1,8,4,0,7,0,6,10,2,3] [] [] t125479 = true := by
  decide +kernel
def t125478 : CertTree := (.branch false t161744 [(3,t161745),(7,t161746)])
theorem t125478_ok : checkTreeNode 11 72 11 [1,8,4,0,7,10,6,0,2,3] [] [] t125478 = true := by
  dsimp only [t125478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161744_ok,t161745_ok,t161746_ok]
  decide +kernel
def t125477 : CertTree := (.branch false t161741 [(5,t161742),(7,t161743)])
theorem t125477_ok : checkTreeNode 11 72 11 [1,8,4,10,7,0,6,0,2,3] [] [] t125477 = true := by
  dsimp only [t125477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161741_ok,t161742_ok,t161743_ok]
  decide +kernel
def t125476 : CertTree := (.dual 16 [(1,p 0x2a520e3c731468a41842082102),(2,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t125476_ok : checkTreeNode 11 72 11 [1,8,4,0,7,0,6,0,2,3] [10] [] t125476 = true := by
  decide +kernel
def t125475 : CertTree := (.advance 2 4 t161740)
theorem t125475_ok : checkTreeNode 11 72 11 [1,0,4,7,0,9,6,8,2,3] [] [] t125475 = true := by
  dsimp only [t125475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161740_ok]
  decide +kernel
def t125474 : CertTree := (.conflictDup 3 5 6 8)
theorem t125474_ok : checkTreeNode 11 72 11 [1,0,4,7,9,8,6,10,2,3] [] [] t125474 = true := by
  decide +kernel
def t125473 : CertTree := (.conflictDup 1 3 5 7)
theorem t125473_ok : checkTreeNode 11 72 11 [1,10,4,7,9,8,6,0,2,3] [] [] t125473 = true := by
  decide +kernel
def t125472 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125472_ok : checkTreeNode 11 72 11 [1,0,4,7,9,8,6,0,2,3] [10] [] t125472 = true := by
  decide +kernel
def t125471 : CertTree := (.advance 2 4 t161739)
theorem t125471_ok : checkTreeNode 11 72 11 [1,9,4,7,8,0,6,0,2,3] [] [] t125471 = true := by
  dsimp only [t125471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161739_ok]
  decide +kernel
def t125470 : CertTree := (.conflictDup 1 3 7 9)
theorem t125470_ok : checkTreeNode 11 72 11 [1,8,4,7,0,0,6,10,2,3] [] [] t125470 = true := by
  decide +kernel
def t125469 : CertTree := (.advance 2 4 t161738)
theorem t125469_ok : checkTreeNode 11 72 11 [1,8,4,7,0,10,6,0,2,3] [] [] t125469 = true := by
  dsimp only [t125469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161738_ok]
  decide +kernel
def t125468 : CertTree := (.advance 2 4 t161737)
theorem t125468_ok : checkTreeNode 11 72 11 [1,8,4,7,10,0,6,0,2,3] [] [] t125468 = true := by
  dsimp only [t125468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161737_ok]
  decide +kernel
def t125467 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t125467_ok : checkTreeNode 11 72 11 [1,8,4,7,0,0,6,0,2,3] [10] [] t125467 = true := by
  decide +kernel
def t125466 : CertTree := (.conflictDup 5 7 7 10)
theorem t125466_ok : checkTreeNode 11 72 11 [1,7,4,0,0,9,6,10,2,3] [] [] t125466 = true := by
  decide +kernel
def t125465 : CertTree := (.advance 1 3 t161736)
theorem t125465_ok : checkTreeNode 11 72 11 [1,7,4,0,10,9,6,0,2,3] [] [] t125465 = true := by
  dsimp only [t125465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161736_ok]
  decide +kernel
def t125464 : CertTree := (.advance 1 3 t161735)
theorem t125464_ok : checkTreeNode 11 72 11 [1,7,4,10,0,9,6,0,2,3] [] [] t125464 = true := by
  dsimp only [t125464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161735_ok]
  decide +kernel
def t125463 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t125463_ok : checkTreeNode 11 72 11 [1,7,4,0,0,9,6,0,2,3] [10] [] t125463 = true := by
  decide +kernel
def t125462 : CertTree := (.conflictDup 0 3 7 9)
theorem t125462_ok : checkTreeNode 11 72 11 [1,7,4,0,9,0,6,10,2,3] [] [] t125462 = true := by
  decide +kernel
def t125461 : CertTree := (.advance 1 3 t161734)
theorem t125461_ok : checkTreeNode 11 72 11 [1,7,4,0,9,10,6,0,2,3] [] [] t125461 = true := by
  dsimp only [t125461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161734_ok]
  decide +kernel
def t125460 : CertTree := (.advance 1 3 t161733)
theorem t125460_ok : checkTreeNode 11 72 11 [1,7,4,10,9,0,6,0,2,3] [] [] t125460 = true := by
  dsimp only [t125460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161733_ok]
  decide +kernel
def t125459 : CertTree := (.dual 16 [(1,p 0x2a520e3c731468a41842082102),(2,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t125459_ok : checkTreeNode 11 72 11 [1,7,4,0,9,0,6,0,2,3] [10] [] t125459 = true := by
  decide +kernel
def t125458 : CertTree := (.conflictDup 0 3 7 9)
theorem t125458_ok : checkTreeNode 11 72 11 [1,7,4,9,0,0,6,10,2,3] [] [] t125458 = true := by
  decide +kernel
def t125457 : CertTree := (.advance 1 3 t161732)
theorem t125457_ok : checkTreeNode 11 72 11 [1,7,4,9,0,10,6,0,2,3] [] [] t125457 = true := by
  dsimp only [t125457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161732_ok]
  decide +kernel
def t125456 : CertTree := (.advance 1 3 t161731)
theorem t125456_ok : checkTreeNode 11 72 11 [1,7,4,9,10,0,6,0,2,3] [] [] t125456 = true := by
  dsimp only [t125456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161731_ok]
  decide +kernel
def t125455 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t125455_ok : checkTreeNode 11 72 11 [1,7,4,9,0,0,6,0,2,3] [10] [] t125455 = true := by
  decide +kernel
def t86574 : CertTree := (.branch false t125518 [(1,t125519),(3,t125520),(4,t125521)])
theorem t86574_ok : checkTreeNode 11 72 10 [1,0,4,0,0,7,9,6,2,3] [] [] t86574 = true := by
  dsimp only [t86574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125518_ok,t125519_ok,t125520_ok,t125521_ok]
  decide +kernel
def t86573 : CertTree := (.branch false t125514 [(1,t125515),(3,t125516),(6,t125517)])
theorem t86573_ok : checkTreeNode 11 72 10 [1,0,4,0,9,7,0,6,2,3] [] [] t86573 = true := by
  dsimp only [t86573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125514_ok,t125515_ok,t125516_ok,t125517_ok]
  decide +kernel
def t86572 : CertTree := (.branch false t125510 [(1,t125511),(4,t125512),(6,t125513)])
theorem t86572_ok : checkTreeNode 11 72 10 [1,0,4,9,0,7,0,6,2,3] [] [] t86572 = true := by
  dsimp only [t86572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125510_ok,t125511_ok,t125512_ok,t125513_ok]
  decide +kernel
def t86571 : CertTree := (.dual 5 [(1,p 0x4c83986922106),(3,p 0x162108)] [])
theorem t86571_ok : checkTreeNode 11 72 10 [1,9,4,0,0,7,0,6,2,3] [] [] t86571 = true := by
  decide +kernel
def t86570 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t86570_ok : checkTreeNode 11 72 10 [1,0,4,0,0,7,0,6,2,3] [9] [] t86570 = true := by
  decide +kernel
def t86569 : CertTree := (.branch false t125506 [(1,t125507),(3,t125508),(5,t125509)])
theorem t86569_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,9,6,2,3] [] [] t86569 = true := by
  dsimp only [t86569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125506_ok,t125507_ok,t125508_ok,t125509_ok]
  decide +kernel
def t86568 : CertTree := (.branch false t125502 [(1,t125503),(3,t125504),(6,t125505)])
theorem t86568_ok : checkTreeNode 11 72 10 [1,0,4,0,7,9,0,6,2,3] [] [] t86568 = true := by
  dsimp only [t86568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125502_ok,t125503_ok,t125504_ok,t125505_ok]
  decide +kernel
def t86567 : CertTree := (.branch false t125498 [(1,t125499),(5,t125500),(6,t125501)])
theorem t86567_ok : checkTreeNode 11 72 10 [1,0,4,9,7,0,0,6,2,3] [] [] t86567 = true := by
  dsimp only [t86567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125498_ok,t125499_ok,t125500_ok,t125501_ok]
  decide +kernel
def t86566 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t86566_ok : checkTreeNode 11 72 10 [1,9,4,0,7,0,0,6,2,3] [] [] t86566 = true := by
  decide +kernel
def t86565 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t86565_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,0,6,2,3] [9] [] t86565 = true := by
  decide +kernel
def t86564 : CertTree := (.conflictDup 4 6 6 8)
theorem t86564_ok : checkTreeNode 11 72 10 [1,0,4,0,8,7,6,9,2,3] [] [] t86564 = true := by
  decide +kernel
def t86563 : CertTree := (.conflictDup 2 4 5 7)
theorem t86563_ok : checkTreeNode 11 72 10 [1,0,4,9,8,7,6,0,2,3] [] [] t86563 = true := by
  decide +kernel
def t86562 : CertTree := (.conflictDup 1 3 5 7)
theorem t86562_ok : checkTreeNode 11 72 10 [1,9,4,0,8,7,6,0,2,3] [] [] t86562 = true := by
  decide +kernel
def t86561 : CertTree := (.branch false t125494 [(1,t125495),(3,t125496),(7,t125497)])
theorem t86561_ok : checkTreeNode 11 72 10 [1,0,4,0,8,7,6,0,2,3] [9] [] t86561 = true := by
  dsimp only [t86561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125494_ok,t125495_ok,t125496_ok,t125497_ok]
  decide +kernel
def t86560 : CertTree := (.branch false t125491 [(1,t125492),(4,t125493)])
theorem t86560_ok : checkTreeNode 11 72 10 [1,0,4,8,0,7,6,9,2,3] [] [] t86560 = true := by
  dsimp only [t86560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125491_ok,t125492_ok,t125493_ok]
  decide +kernel
def t86559 : CertTree := (.branch false t125488 [(1,t125489),(7,t125490)])
theorem t86559_ok : checkTreeNode 11 72 10 [1,0,4,8,9,7,6,0,2,3] [] [] t86559 = true := by
  dsimp only [t86559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125488_ok,t125489_ok,t125490_ok]
  decide +kernel
def t86558 : CertTree := (.conflictDup 1 3 5 7)
theorem t86558_ok : checkTreeNode 11 72 10 [1,9,4,8,0,7,6,0,2,3] [] [] t86558 = true := by
  decide +kernel
def t86557 : CertTree := (.dual 10003 [(53,p 0x2a520e25061e39481ca31a3082),(263,p 0x2a520e21061e314818a3122082),(947,p 0x2a520e21061e314814a3122082),(53,p 0x2a4a0e21061e314814a3122082),(263,p 0x29081a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t86557_ok : checkTreeNode 11 72 10 [1,0,4,8,0,7,6,0,2,3] [9] [] t86557 = true := by
  decide +kernel
def t86556 : CertTree := (.conflictDup 4 6 6 9)
theorem t86556_ok : checkTreeNode 11 72 10 [1,0,4,0,7,9,6,8,2,3] [] [] t86556 = true := by
  decide +kernel
def t86555 : CertTree := (.conflictDup 2 4 7 10)
theorem t86555_ok : checkTreeNode 11 72 10 [1,0,4,9,7,0,6,8,2,3] [] [] t86555 = true := by
  decide +kernel
def t86554 : CertTree := (.conflictDup 1 3 7 10)
theorem t86554_ok : checkTreeNode 11 72 10 [1,9,4,0,7,0,6,8,2,3] [] [] t86554 = true := by
  decide +kernel
def t86553 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t86553_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,6,8,2,3] [9] [] t86553 = true := by
  decide +kernel
def t86552 : CertTree := (.conflictDup 5 7 7 10)
theorem t86552_ok : checkTreeNode 11 72 10 [1,0,4,0,7,8,6,9,2,3] [] [] t86552 = true := by
  decide +kernel
def t86551 : CertTree := (.branch false t125485 [(1,t125486),(7,t125487)])
theorem t86551_ok : checkTreeNode 11 72 10 [1,0,4,9,7,8,6,0,2,3] [] [] t86551 = true := by
  dsimp only [t86551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125485_ok,t125486_ok,t125487_ok]
  decide +kernel
def t86550 : CertTree := (.conflictDup 0 3 5 7)
theorem t86550_ok : checkTreeNode 11 72 10 [1,9,4,0,7,8,6,0,2,3] [] [] t86550 = true := by
  decide +kernel
def t86549 : CertTree := (.branch false t125481 [(1,t125482),(3,t125483),(7,t125484)])
theorem t86549_ok : checkTreeNode 11 72 10 [1,0,4,0,7,8,6,0,2,3] [9] [] t86549 = true := by
  dsimp only [t86549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125481_ok,t125482_ok,t125483_ok,t125484_ok]
  decide +kernel
def t86548 : CertTree := (.conflictDup 3 5 6 8)
theorem t86548_ok : checkTreeNode 11 72 10 [1,0,4,8,7,0,6,9,2,3] [] [] t86548 = true := by
  decide +kernel
def t86547 : CertTree := (.conflictDup 3 5 5 7)
theorem t86547_ok : checkTreeNode 11 72 10 [1,0,4,8,7,9,6,0,2,3] [] [] t86547 = true := by
  decide +kernel
def t86546 : CertTree := (.advance 0 2 t125480)
theorem t86546_ok : checkTreeNode 11 72 10 [1,9,4,8,7,0,6,0,2,3] [] [] t86546 = true := by
  dsimp only [t86546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125480_ok]
  decide +kernel
def t86545 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86545_ok : checkTreeNode 11 72 10 [1,0,4,8,7,0,6,0,2,3] [9] [] t86545 = true := by
  decide +kernel
def t86544 : CertTree := (.branch false t125476 [(3,t125477),(5,t125478),(7,t125479)])
theorem t86544_ok : checkTreeNode 11 72 10 [1,8,4,0,7,0,6,0,2,3] [] [] t86544 = true := by
  dsimp only [t86544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125476_ok,t125477_ok,t125478_ok,t125479_ok]
  decide +kernel
def t86543 : CertTree := (.advance 7 9 t125475)
theorem t86543_ok : checkTreeNode 11 72 10 [1,0,4,7,0,9,6,8,2,3] [] [] t86543 = true := by
  dsimp only [t86543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125475_ok]
  decide +kernel
def t86542 : CertTree := (.conflictDup 3 5 6 9)
theorem t86542_ok : checkTreeNode 11 72 10 [1,0,4,7,9,0,6,8,2,3] [] [] t86542 = true := by
  decide +kernel
def t86541 : CertTree := (.conflictDup 1 3 7 10)
theorem t86541_ok : checkTreeNode 11 72 10 [1,9,4,7,0,0,6,8,2,3] [] [] t86541 = true := by
  decide +kernel
def t86540 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t86540_ok : checkTreeNode 11 72 10 [1,0,4,7,0,0,6,8,2,3] [9] [] t86540 = true := by
  decide +kernel
def t86539 : CertTree := (.conflictDup 5 7 7 10)
theorem t86539_ok : checkTreeNode 11 72 10 [1,0,4,7,0,8,6,9,2,3] [] [] t86539 = true := by
  decide +kernel
def t86538 : CertTree := (.branch false t125472 [(1,t125473),(7,t125474)])
theorem t86538_ok : checkTreeNode 11 72 10 [1,0,4,7,9,8,6,0,2,3] [] [] t86538 = true := by
  dsimp only [t86538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125472_ok,t125473_ok,t125474_ok]
  decide +kernel
def t86537 : CertTree := (.conflictDup 0 3 5 7)
theorem t86537_ok : checkTreeNode 11 72 10 [1,9,4,7,0,8,6,0,2,3] [] [] t86537 = true := by
  decide +kernel
def t86536 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86536_ok : checkTreeNode 11 72 10 [1,0,4,7,0,8,6,0,2,3] [9] [] t86536 = true := by
  decide +kernel
def t86535 : CertTree := (.conflictDup 2 4 7 9)
theorem t86535_ok : checkTreeNode 11 72 10 [1,0,4,7,8,0,6,9,2,3] [] [] t86535 = true := by
  decide +kernel
def t86534 : CertTree := (.conflictDup 3 5 5 7)
theorem t86534_ok : checkTreeNode 11 72 10 [1,0,4,7,8,9,6,0,2,3] [] [] t86534 = true := by
  decide +kernel
def t86533 : CertTree := (.advance 0 2 t125471)
theorem t86533_ok : checkTreeNode 11 72 10 [1,9,4,7,8,0,6,0,2,3] [] [] t86533 = true := by
  dsimp only [t86533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125471_ok]
  decide +kernel
def t86532 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86532_ok : checkTreeNode 11 72 10 [1,0,4,7,8,0,6,0,2,3] [9] [] t86532 = true := by
  decide +kernel
def t86531 : CertTree := (.branch false t125467 [(4,t125468),(5,t125469),(7,t125470)])
theorem t86531_ok : checkTreeNode 11 72 10 [1,8,4,7,0,0,6,0,2,3] [] [] t86531 = true := by
  dsimp only [t86531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125467_ok,t125468_ok,t125469_ok,t125470_ok]
  decide +kernel
def t86530 : CertTree := (.conflictDup 1 3 7 9)
theorem t86530_ok : checkTreeNode 11 72 10 [1,7,4,0,0,0,6,9,2,3] [] [] t86530 = true := by
  decide +kernel
def t86529 : CertTree := (.branch false t125463 [(3,t125464),(4,t125465),(7,t125466)])
theorem t86529_ok : checkTreeNode 11 72 10 [1,7,4,0,0,9,6,0,2,3] [] [] t86529 = true := by
  dsimp only [t86529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125463_ok,t125464_ok,t125465_ok,t125466_ok]
  decide +kernel
def t86528 : CertTree := (.branch false t125459 [(3,t125460),(5,t125461),(7,t125462)])
theorem t86528_ok : checkTreeNode 11 72 10 [1,7,4,0,9,0,6,0,2,3] [] [] t86528 = true := by
  dsimp only [t86528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125459_ok,t125460_ok,t125461_ok,t125462_ok]
  decide +kernel
def t86527 : CertTree := (.branch false t125455 [(4,t125456),(5,t125457),(7,t125458)])
theorem t86527_ok : checkTreeNode 11 72 10 [1,7,4,9,0,0,6,0,2,3] [] [] t86527 = true := by
  dsimp only [t86527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125455_ok,t125456_ok,t125457_ok,t125458_ok]
  decide +kernel
def t86526 : CertTree := (.dual 9 [(1,p 0x54a41c89e58841842082102),(2,p 0x84207962108)] [])
theorem t86526_ok : checkTreeNode 11 72 10 [1,7,4,0,0,0,6,0,2,3] [9] [] t86526 = true := by
  decide +kernel
def t52025 : CertTree := (.branch false t86570 [(1,t86571),(3,t86572),(4,t86573),(6,t86574)])
theorem t52025_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,0,6,2,3] [] [] t52025 = true := by
  dsimp only [t52025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86570_ok,t86571_ok,t86572_ok,t86573_ok,t86574_ok]
  decide +kernel
def t52024 : CertTree := (.branch false t86565 [(1,t86566),(3,t86567),(5,t86568),(6,t86569)])
theorem t52024_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,0,6,2,3] [] [] t52024 = true := by
  dsimp only [t52024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86565_ok,t86566_ok,t86567_ok,t86568_ok,t86569_ok]
  decide +kernel
def t52023 : CertTree := (.conflictDup 5 7 7 10)
theorem t52023_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,6,8,2,3] [] [] t52023 = true := by
  decide +kernel
def t52022 : CertTree := (.branch false t86561 [(1,t86562),(3,t86563),(7,t86564)])
theorem t52022_ok : checkTreeNode 11 72 9 [1,0,4,0,8,7,6,0,2,3] [] [] t52022 = true := by
  dsimp only [t52022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86561_ok,t86562_ok,t86563_ok,t86564_ok]
  decide +kernel
def t52021 : CertTree := (.branch false t86557 [(1,t86558),(4,t86559),(7,t86560)])
theorem t52021_ok : checkTreeNode 11 72 9 [1,0,4,8,0,7,6,0,2,3] [] [] t52021 = true := by
  dsimp only [t52021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86557_ok,t86558_ok,t86559_ok,t86560_ok]
  decide +kernel
def t52020 : CertTree := (.conflictDup 0 3 5 7)
theorem t52020_ok : checkTreeNode 11 72 9 [1,8,4,0,0,7,6,0,2,3] [] [] t52020 = true := by
  decide +kernel
def t52019 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t52019_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,6,0,2,3] [8] [] t52019 = true := by
  decide +kernel
def t52018 : CertTree := (.branch false t86553 [(1,t86554),(3,t86555),(5,t86556)])
theorem t52018_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,6,8,2,3] [] [] t52018 = true := by
  dsimp only [t52018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86553_ok,t86554_ok,t86555_ok,t86556_ok]
  decide +kernel
def t52017 : CertTree := (.branch false t86549 [(1,t86550),(3,t86551),(7,t86552)])
theorem t52017_ok : checkTreeNode 11 72 9 [1,0,4,0,7,8,6,0,2,3] [] [] t52017 = true := by
  dsimp only [t52017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86549_ok,t86550_ok,t86551_ok,t86552_ok]
  decide +kernel
def t52016 : CertTree := (.branch false t86545 [(1,t86546),(5,t86547),(7,t86548)])
theorem t52016_ok : checkTreeNode 11 72 9 [1,0,4,8,7,0,6,0,2,3] [] [] t52016 = true := by
  dsimp only [t52016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86545_ok,t86546_ok,t86547_ok,t86548_ok]
  decide +kernel
def t52015 : CertTree := (.advance 0 2 t86544)
theorem t52015_ok : checkTreeNode 11 72 9 [1,8,4,0,7,0,6,0,2,3] [] [] t52015 = true := by
  dsimp only [t52015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86544_ok]
  decide +kernel
def t52014 : CertTree := (.dual 10001 [(714,p 0x54a41c78e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0xa42078c628b10830e1882)] [])
theorem t52014_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,6,0,2,3] [8] [] t52014 = true := by
  decide +kernel
def t52013 : CertTree := (.branch false t86540 [(1,t86541),(4,t86542),(5,t86543)])
theorem t52013_ok : checkTreeNode 11 72 9 [1,0,4,7,0,0,6,8,2,3] [] [] t52013 = true := by
  dsimp only [t52013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86540_ok,t86541_ok,t86542_ok,t86543_ok]
  decide +kernel
def t52012 : CertTree := (.branch false t86536 [(1,t86537),(4,t86538),(7,t86539)])
theorem t52012_ok : checkTreeNode 11 72 9 [1,0,4,7,0,8,6,0,2,3] [] [] t52012 = true := by
  dsimp only [t52012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86536_ok,t86537_ok,t86538_ok,t86539_ok]
  decide +kernel
def t52011 : CertTree := (.branch false t86532 [(1,t86533),(5,t86534),(7,t86535)])
theorem t52011_ok : checkTreeNode 11 72 9 [1,0,4,7,8,0,6,0,2,3] [] [] t52011 = true := by
  dsimp only [t52011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86532_ok,t86533_ok,t86534_ok,t86535_ok]
  decide +kernel
def t52010 : CertTree := (.advance 0 2 t86531)
theorem t52010_ok : checkTreeNode 11 72 9 [1,8,4,7,0,0,6,0,2,3] [] [] t52010 = true := by
  dsimp only [t52010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86531_ok]
  decide +kernel
def t52009 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t52009_ok : checkTreeNode 11 72 9 [1,0,4,7,0,0,6,0,2,3] [8] [] t52009 = true := by
  decide +kernel
def t52008 : CertTree := (.branch false t86526 [(3,t86527),(4,t86528),(5,t86529),(7,t86530)])
theorem t52008_ok : checkTreeNode 11 72 9 [1,7,4,0,0,0,6,0,2,3] [] [] t52008 = true := by
  dsimp only [t52008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86526_ok,t86527_ok,t86528_ok,t86529_ok,t86530_ok]
  decide +kernel
def t26709 : CertTree := (.dual 8 [(1,p 0x1334b14830e1882),(1,p 0xf34b14830e1882)] [])
theorem t26709_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,7,6,2,3] [] [] t26709 = true := by
  decide +kernel
def t26708 : CertTree := (.advance 7 9 t52025)
theorem t26708_ok : checkTreeNode 11 72 8 [1,0,4,0,0,7,0,6,2,3] [] [] t26708 = true := by
  dsimp only [t26708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52025_ok]
  decide +kernel
def t26707 : CertTree := (.advance 7 9 t52024)
theorem t26707_ok : checkTreeNode 11 72 8 [1,0,4,0,7,0,0,6,2,3] [] [] t26707 = true := by
  dsimp only [t26707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52024_ok]
  decide +kernel
def t26706 : CertTree := (.conflictDup 2 4 7 10)
theorem t26706_ok : checkTreeNode 11 72 8 [1,0,4,7,0,0,0,6,2,3] [] [] t26706 = true := by
  decide +kernel
def t26705 : CertTree := (.conflictDup 1 3 7 10)
theorem t26705_ok : checkTreeNode 11 72 8 [1,7,4,0,0,0,0,6,2,3] [] [] t26705 = true := by
  decide +kernel
def t26704 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t26704_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,0,6,2,3] [7] [] t26704 = true := by
  decide +kernel
def t26703 : CertTree := (.dual 8 [(1,p 0x1334b14830e1882),(1,p 0xf34b14830e1882)] [])
theorem t26703_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,6,7,2,3] [] [] t26703 = true := by
  decide +kernel
def t26702 : CertTree := (.branch false t52019 [(1,t52020),(3,t52021),(4,t52022),(7,t52023)])
theorem t26702_ok : checkTreeNode 11 72 8 [1,0,4,0,0,7,6,0,2,3] [] [] t26702 = true := by
  dsimp only [t26702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52019_ok,t52020_ok,t52021_ok,t52022_ok,t52023_ok]
  decide +kernel
def t26701 : CertTree := (.branch false t52014 [(1,t52015),(3,t52016),(5,t52017),(7,t52018)])
theorem t26701_ok : checkTreeNode 11 72 8 [1,0,4,0,7,0,6,0,2,3] [] [] t26701 = true := by
  dsimp only [t26701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52014_ok,t52015_ok,t52016_ok,t52017_ok,t52018_ok]
  decide +kernel
def t26700 : CertTree := (.branch false t52009 [(1,t52010),(4,t52011),(5,t52012),(7,t52013)])
theorem t26700_ok : checkTreeNode 11 72 8 [1,0,4,7,0,0,6,0,2,3] [] [] t26700 = true := by
  dsimp only [t26700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52009_ok,t52010_ok,t52011_ok,t52012_ok,t52013_ok]
  decide +kernel
def t26699 : CertTree := (.advance 0 2 t52008)
theorem t26699_ok : checkTreeNode 11 72 8 [1,7,4,0,0,0,6,0,2,3] [] [] t26699 = true := by
  dsimp only [t26699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52008_ok]
  decide +kernel
def t26698 : CertTree := (.dual 16 [(2,p 0xa9483913cd1483122082),(1,p 0x12840f34910830e1882)] [])
theorem t26698_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,6,0,2,3] [7] [] t26698 = true := by
  decide +kernel
def t11022 : CertTree := (.dual 10000 [(57,p 0x155554472906962882),(1150,p 0x155513c62905922082),(230,p 0x153cf34629048e1882),(230,p 0x153cd34629048a1082),(632,p 0x3cd14a50a1082)] [])
theorem t11022_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,0,2,3] [6] [] t11022 = true := by
  decide +kernel
def t11021 : CertTree := (.branch false t26704 [(1,t26705),(3,t26706),(4,t26707),(5,t26708),(6,t26709)])
theorem t11021_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,6,2,3] [] [] t11021 = true := by
  dsimp only [t11021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26704_ok,t26705_ok,t26706_ok,t26707_ok,t26708_ok,t26709_ok]
  decide +kernel
def t11020 : CertTree := (.branch false t26698 [(1,t26699),(3,t26700),(4,t26701),(5,t26702),(7,t26703)])
theorem t11020_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,6,0,2,3] [] [] t11020 = true := by
  dsimp only [t11020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26698_ok,t26699_ok,t26700_ok,t26701_ok,t26702_ok,t26703_ok]
  decide +kernel
end Pure11L72
