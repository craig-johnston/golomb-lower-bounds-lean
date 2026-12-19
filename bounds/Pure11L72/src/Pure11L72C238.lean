import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229573 : CertTree := (.conflictDup 2 4 8 10)
theorem t229573_ok : checkTreeNode 11 72 17 [2,6,1,16,4,11,3,10,12,5] [] [] t229573 = true := by
  decide +kernel
def t229572 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229572_ok : checkTreeNode 11 72 17 [2,6,1,0,4,11,3,10,12,5] [16] [] t229572 = true := by
  decide +kernel
def t227941 : CertTree := (.branch false t229572 [(3,t229573)])
theorem t227941_ok : checkTreeNode 11 72 16 [2,6,1,0,4,11,3,10,12,5] [] [] t227941 = true := by
  dsimp only [t227941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229572_ok,t229573_ok]
  decide +kernel
def t224777 : CertTree := (.conflictDup 3 5 7 9)
theorem t224777_ok : checkTreeNode 11 72 15 [2,7,1,14,4,13,3,12,6,5] [] [] t224777 = true := by
  decide +kernel
def t224776 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224776_ok : checkTreeNode 11 72 15 [2,7,1,0,4,13,3,12,6,5] [14] [] t224776 = true := by
  decide +kernel
def t224775 : CertTree := (.advance 4 6 t227941)
theorem t224775_ok : checkTreeNode 11 72 15 [2,6,1,0,4,11,3,10,12,5] [] [] t224775 = true := by
  dsimp only [t224775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227941_ok]
  decide +kernel
def t217668 : CertTree := (.branch false t224776 [(3,t224777)])
theorem t217668_ok : checkTreeNode 11 72 14 [2,7,1,0,4,13,3,12,6,5] [] [] t217668 = true := by
  dsimp only [t217668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224776_ok,t224777_ok]
  decide +kernel
def t217667 : CertTree := (.conflictDup 0 4 7 10)
theorem t217667_ok : checkTreeNode 11 72 14 [2,7,1,13,4,0,3,12,6,5] [] [] t217667 = true := by
  decide +kernel
def t217666 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217666_ok : checkTreeNode 11 72 14 [2,7,1,0,4,0,3,12,6,5] [13] [] t217666 = true := by
  decide +kernel
def t217665 : CertTree := (.conflictDup 4 7 7 9)
theorem t217665_ok : checkTreeNode 11 72 14 [2,7,1,0,4,12,3,13,6,5] [] [] t217665 = true := by
  decide +kernel
def t217664 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t217664_ok : checkTreeNode 11 72 14 [2,7,1,13,4,12,3,0,6,5] [] [] t217664 = true := by
  decide +kernel
def t217663 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t217663_ok : checkTreeNode 11 72 14 [2,7,1,0,4,12,3,0,6,5] [13] [] t217663 = true := by
  decide +kernel
def t217662 : CertTree := (.advance 5 7 t224775)
theorem t217662_ok : checkTreeNode 11 72 14 [2,6,1,0,4,11,3,10,12,5] [] [] t217662 = true := by
  dsimp only [t217662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224775_ok]
  decide +kernel
def t217661 : CertTree := (.conflictDup 4 6 7 9)
theorem t217661_ok : checkTreeNode 11 72 14 [2,7,1,0,4,13,3,12,5,6] [] [] t217661 = true := by
  decide +kernel
def t217660 : CertTree := (.conflictDup 0 4 7 10)
theorem t217660_ok : checkTreeNode 11 72 14 [2,7,1,13,4,0,3,12,5,6] [] [] t217660 = true := by
  decide +kernel
def t217659 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217659_ok : checkTreeNode 11 72 14 [2,7,1,0,4,0,3,12,5,6] [13] [] t217659 = true := by
  decide +kernel
def t217658 : CertTree := (.conflictDup 4 6 6 8)
theorem t217658_ok : checkTreeNode 11 72 14 [2,7,1,0,4,12,3,13,5,6] [] [] t217658 = true := by
  decide +kernel
def t217657 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t217657_ok : checkTreeNode 11 72 14 [2,7,1,13,4,12,3,0,5,6] [] [] t217657 = true := by
  decide +kernel
def t217656 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217656_ok : checkTreeNode 11 72 14 [2,7,1,0,4,12,3,0,5,6] [13] [] t217656 = true := by
  decide +kernel
def t203214 : CertTree := (.branch false t217666 [(3,t217667),(5,t217668)])
theorem t203214_ok : checkTreeNode 11 72 13 [2,7,1,0,4,0,3,12,6,5] [] [] t203214 = true := by
  dsimp only [t203214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217666_ok,t217667_ok,t217668_ok]
  decide +kernel
def t203213 : CertTree := (.branch false t217663 [(3,t217664),(7,t217665)])
theorem t203213_ok : checkTreeNode 11 72 13 [2,7,1,0,4,12,3,0,6,5] [] [] t203213 = true := by
  dsimp only [t203213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217663_ok,t217664_ok,t217665_ok]
  decide +kernel
def t203212 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t203212_ok : checkTreeNode 11 72 13 [2,7,1,12,4,0,3,0,6,5] [] [] t203212 = true := by
  decide +kernel
def t203211 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t203211_ok : checkTreeNode 11 72 13 [2,7,1,0,4,0,3,0,6,5] [12] [] t203211 = true := by
  decide +kernel
def t203210 : CertTree := (.conflictDup 5 7 8 10)
theorem t203210_ok : checkTreeNode 11 72 13 [2,6,1,0,4,12,3,11,10,5] [] [] t203210 = true := by
  decide +kernel
def t203209 : CertTree := (.conflictDup 0 4 7 9)
theorem t203209_ok : checkTreeNode 11 72 13 [2,6,1,12,4,0,3,11,10,5] [] [] t203209 = true := by
  decide +kernel
def t203208 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203208_ok : checkTreeNode 11 72 13 [2,6,1,0,4,0,3,11,10,5] [12] [] t203208 = true := by
  decide +kernel
def t203207 : CertTree := (.conflictDup 4 6 8 10)
theorem t203207_ok : checkTreeNode 11 72 13 [2,6,1,0,4,12,3,10,11,5] [] [] t203207 = true := by
  decide +kernel
def t203206 : CertTree := (.conflictDup 3 5 8 10)
theorem t203206_ok : checkTreeNode 11 72 13 [2,6,1,12,4,0,3,10,11,5] [] [] t203206 = true := by
  decide +kernel
def t203205 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203205_ok : checkTreeNode 11 72 13 [2,6,1,0,4,0,3,10,11,5] [12] [] t203205 = true := by
  decide +kernel
def t203204 : CertTree := (.advance 6 8 t217662)
theorem t203204_ok : checkTreeNode 11 72 13 [2,6,1,0,4,11,3,10,12,5] [] [] t203204 = true := by
  dsimp only [t203204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217662_ok]
  decide +kernel
def t203203 : CertTree := (.conflictDup 2 4 6 8)
theorem t203203_ok : checkTreeNode 11 72 13 [2,6,1,12,4,11,3,10,0,5] [] [] t203203 = true := by
  decide +kernel
def t203202 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203202_ok : checkTreeNode 11 72 13 [2,6,1,0,4,11,3,10,0,5] [12] [] t203202 = true := by
  decide +kernel
def t203201 : CertTree := (.branch false t217659 [(3,t217660),(5,t217661)])
theorem t203201_ok : checkTreeNode 11 72 13 [2,7,1,0,4,0,3,12,5,6] [] [] t203201 = true := by
  dsimp only [t203201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217659_ok,t217660_ok,t217661_ok]
  decide +kernel
def t203200 : CertTree := (.branch false t217656 [(3,t217657),(7,t217658)])
theorem t203200_ok : checkTreeNode 11 72 13 [2,7,1,0,4,12,3,0,5,6] [] [] t203200 = true := by
  dsimp only [t203200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217656_ok,t217657_ok,t217658_ok]
  decide +kernel
def t203199 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t203199_ok : checkTreeNode 11 72 13 [2,7,1,12,4,0,3,0,5,6] [] [] t203199 = true := by
  decide +kernel
def t203198 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t203198_ok : checkTreeNode 11 72 13 [2,7,1,0,4,0,3,0,5,6] [12] [] t203198 = true := by
  decide +kernel
def t177094 : CertTree := (.branch false t203211 [(3,t203212),(5,t203213),(7,t203214)])
theorem t177094_ok : checkTreeNode 11 72 12 [2,7,1,0,4,0,3,0,6,5] [] [] t177094 = true := by
  dsimp only [t177094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203211_ok,t203212_ok,t203213_ok,t203214_ok]
  decide +kernel
def t177093 : CertTree := (.branch false t203208 [(3,t203209),(5,t203210)])
theorem t177093_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,3,11,10,5] [] [] t177093 = true := by
  dsimp only [t177093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203208_ok,t203209_ok,t203210_ok]
  decide +kernel
def t177092 : CertTree := (.conflictDup 4 6 8 10)
theorem t177092_ok : checkTreeNode 11 72 12 [2,6,1,0,4,11,3,0,10,5] [] [] t177092 = true := by
  decide +kernel
def t177091 : CertTree := (.conflictDup 3 5 8 10)
theorem t177091_ok : checkTreeNode 11 72 12 [2,6,1,11,4,0,3,0,10,5] [] [] t177091 = true := by
  decide +kernel
def t177090 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t177090_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,3,0,10,5] [11] [] t177090 = true := by
  decide +kernel
def t177089 : CertTree := (.branch false t203205 [(3,t203206),(5,t203207)])
theorem t177089_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,3,10,11,5] [] [] t177089 = true := by
  dsimp only [t177089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203205_ok,t203206_ok,t203207_ok]
  decide +kernel
def t177088 : CertTree := (.branch false t203202 [(3,t203203),(8,t203204)])
theorem t177088_ok : checkTreeNode 11 72 12 [2,6,1,0,4,11,3,10,0,5] [] [] t177088 = true := by
  dsimp only [t177088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203202_ok,t203203_ok,t203204_ok]
  decide +kernel
def t177087 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177087_ok : checkTreeNode 11 72 12 [2,6,1,11,4,0,3,10,0,5] [] [] t177087 = true := by
  decide +kernel
def t177086 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177086_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,3,10,0,5] [11] [] t177086 = true := by
  decide +kernel
def t177085 : CertTree := (.branch false t203198 [(3,t203199),(5,t203200),(7,t203201)])
theorem t177085_ok : checkTreeNode 11 72 12 [2,7,1,0,4,0,3,0,5,6] [] [] t177085 = true := by
  dsimp only [t177085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203198_ok,t203199_ok,t203200_ok,t203201_ok]
  decide +kernel
def t142623 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142623_ok : checkTreeNode 11 72 11 [2,0,1,6,0,8,3,10,4,5] [] [] t142623 = true := by
  decide +kernel
def t142622 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t142622_ok : checkTreeNode 11 72 11 [2,0,1,6,10,8,3,0,4,5] [] [] t142622 = true := by
  decide +kernel
def t142621 : CertTree := (.conflictDup 1 3 5 7)
theorem t142621_ok : checkTreeNode 11 72 11 [2,10,1,6,0,8,3,0,4,5] [] [] t142621 = true := by
  decide +kernel
def t142620 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142620_ok : checkTreeNode 11 72 11 [2,0,1,6,0,8,3,0,4,5] [10] [] t142620 = true := by
  decide +kernel
def t142619 : CertTree := (.advance 8 10 t177094)
theorem t142619_ok : checkTreeNode 11 72 11 [2,7,1,0,4,0,3,0,6,5] [] [] t142619 = true := by
  dsimp only [t142619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177094_ok]
  decide +kernel
def t142618 : CertTree := (.branch false t177090 [(3,t177091),(5,t177092),(7,t177093)])
theorem t142618_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,3,0,10,5] [] [] t142618 = true := by
  dsimp only [t142618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177090_ok,t177091_ok,t177092_ok,t177093_ok]
  decide +kernel
def t142617 : CertTree := (.branch false t177086 [(3,t177087),(5,t177088),(8,t177089)])
theorem t142617_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,3,10,0,5] [] [] t142617 = true := by
  dsimp only [t142617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177086_ok,t177087_ok,t177088_ok,t177089_ok]
  decide +kernel
def t142616 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t142616_ok : checkTreeNode 11 72 11 [2,6,1,0,4,10,3,0,0,5] [] [] t142616 = true := by
  decide +kernel
def t142615 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t142615_ok : checkTreeNode 11 72 11 [2,6,1,10,4,0,3,0,0,5] [] [] t142615 = true := by
  decide +kernel
def t142614 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t142614_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,3,0,0,5] [10] [] t142614 = true := by
  decide +kernel
def t142613 : CertTree := (.advance 8 10 t177085)
theorem t142613_ok : checkTreeNode 11 72 11 [2,7,1,0,4,0,3,0,5,6] [] [] t142613 = true := by
  dsimp only [t142613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177085_ok]
  decide +kernel
def t103184 : CertTree := (.branch false t142620 [(1,t142621),(4,t142622),(7,t142623)])
theorem t103184_ok : checkTreeNode 11 72 10 [2,0,1,6,0,8,3,0,4,5] [] [] t103184 = true := by
  dsimp only [t103184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142620_ok,t142621_ok,t142622_ok,t142623_ok]
  decide +kernel
def t103183 : CertTree := (.advance 0 3 t142619)
theorem t103183_ok : checkTreeNode 11 72 10 [2,7,1,0,4,0,3,0,6,5] [] [] t103183 = true := by
  dsimp only [t103183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142619_ok]
  decide +kernel
def t103182 : CertTree := (.branch false t142614 [(3,t142615),(5,t142616),(7,t142617),(8,t142618)])
theorem t103182_ok : checkTreeNode 11 72 10 [2,6,1,0,4,0,3,0,0,5] [] [] t103182 = true := by
  dsimp only [t103182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142614_ok,t142615_ok,t142616_ok,t142617_ok,t142618_ok]
  decide +kernel
def t103181 : CertTree := (.advance 0 3 t142613)
theorem t103181_ok : checkTreeNode 11 72 10 [2,7,1,0,4,0,3,0,5,6] [] [] t103181 = true := by
  dsimp only [t103181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142613_ok]
  decide +kernel
def t63958 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t63958_ok : checkTreeNode 11 72 9 [2,0,1,0,6,7,3,8,4,5] [] [] t63958 = true := by
  decide +kernel
def t63957 : CertTree := (.conflictDup 2 4 8 10)
theorem t63957_ok : checkTreeNode 11 72 9 [2,0,1,8,6,7,3,0,4,5] [] [] t63957 = true := by
  decide +kernel
def t63956 : CertTree := (.conflictDup 1 3 8 10)
theorem t63956_ok : checkTreeNode 11 72 9 [2,8,1,0,6,7,3,0,4,5] [] [] t63956 = true := by
  decide +kernel
def t63955 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t63955_ok : checkTreeNode 11 72 9 [2,0,1,0,6,7,3,0,4,5] [8] [] t63955 = true := by
  decide +kernel
def t63954 : CertTree := (.dual 10002 [(833,p 0x99a314818a3122082),(834,p 0x89a314814a3122082)] [])
theorem t63954_ok : checkTreeNode 11 72 9 [2,0,1,6,0,0,3,8,4,5] [] [] t63954 = true := by
  decide +kernel
def t63953 : CertTree := (.advance 8 10 t103184)
theorem t63953_ok : checkTreeNode 11 72 9 [2,0,1,6,0,8,3,0,4,5] [] [] t63953 = true := by
  dsimp only [t63953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103184_ok]
  decide +kernel
def t63952 : CertTree := (.dual 20 [(1,p 0x2a520e44731439881cc3162882),(1,p 0x15290722398a18c4122082),(1,p 0x1529071e398a18c4122082)] [])
theorem t63952_ok : checkTreeNode 11 72 9 [2,0,1,6,8,0,3,0,4,5] [] [] t63952 = true := by
  decide +kernel
def t63951 : CertTree := (.conflictDup 1 3 8 10)
theorem t63951_ok : checkTreeNode 11 72 9 [2,8,1,6,0,0,3,0,4,5] [] [] t63951 = true := by
  decide +kernel
def t63950 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t63950_ok : checkTreeNode 11 72 9 [2,0,1,6,0,0,3,0,4,5] [8] [] t63950 = true := by
  decide +kernel
def t63949 : CertTree := (.conflictDup 6 8 8 10)
theorem t63949_ok : checkTreeNode 11 72 9 [2,0,1,0,0,4,3,8,6,5] [] [] t63949 = true := by
  decide +kernel
def t63948 : CertTree := (.dual 10003 [(667,p 0x2a520e290612828f1c83162082),(1333,p 0x890838910830e1882)] [])
theorem t63948_ok : checkTreeNode 11 72 9 [2,0,1,0,8,4,3,0,6,5] [] [] t63948 = true := by
  decide +kernel
def t63947 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t63947_ok : checkTreeNode 11 72 9 [2,0,1,8,0,4,3,0,6,5] [] [] t63947 = true := by
  decide +kernel
def t63946 : CertTree := (.conflictDup 0 3 8 10)
theorem t63946_ok : checkTreeNode 11 72 9 [2,8,1,0,0,4,3,0,6,5] [] [] t63946 = true := by
  decide +kernel
def t63945 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63945_ok : checkTreeNode 11 72 9 [2,0,1,0,0,4,3,0,6,5] [8] [] t63945 = true := by
  decide +kernel
def t63944 : CertTree := (.conflictDup 6 8 8 10)
theorem t63944_ok : checkTreeNode 11 72 9 [2,0,1,0,0,4,3,8,5,6] [] [] t63944 = true := by
  decide +kernel
def t63943 : CertTree := (.dual 10003 [(667,p 0x2a520e290612828f1c83162082),(333,p 0x13250710830910830e1882),(1000,p 0x10840910830e1882)] [])
theorem t63943_ok : checkTreeNode 11 72 9 [2,0,1,0,8,4,3,0,5,6] [] [] t63943 = true := by
  decide +kernel
def t63942 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t63942_ok : checkTreeNode 11 72 9 [2,0,1,8,0,4,3,0,5,6] [] [] t63942 = true := by
  decide +kernel
def t63941 : CertTree := (.conflictDup 0 3 8 10)
theorem t63941_ok : checkTreeNode 11 72 9 [2,8,1,0,0,4,3,0,5,6] [] [] t63941 = true := by
  decide +kernel
def t63940 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63940_ok : checkTreeNode 11 72 9 [2,0,1,0,0,4,3,0,5,6] [8] [] t63940 = true := by
  decide +kernel
def t63939 : CertTree := (.advance 0 2 t103183)
theorem t63939_ok : checkTreeNode 11 72 9 [2,7,1,0,4,0,3,0,6,5] [] [] t63939 = true := by
  dsimp only [t63939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103183_ok]
  decide +kernel
def t63938 : CertTree := (.advance 0 3 t103182)
theorem t63938_ok : checkTreeNode 11 72 9 [2,6,1,0,4,0,3,0,0,5] [] [] t63938 = true := by
  dsimp only [t63938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103182_ok]
  decide +kernel
def t63937 : CertTree := (.advance 0 2 t103181)
theorem t63937_ok : checkTreeNode 11 72 9 [2,7,1,0,4,0,3,0,5,6] [] [] t63937 = true := by
  dsimp only [t63937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103181_ok]
  decide +kernel
def t32794 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32794_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,3,7,4,5] [] [] t32794 = true := by
  decide +kernel
def t32793 : CertTree := (.branch false t63955 [(1,t63956),(3,t63957),(7,t63958)])
theorem t32793_ok : checkTreeNode 11 72 8 [2,0,1,0,6,7,3,0,4,5] [] [] t32793 = true := by
  dsimp only [t32793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63955_ok,t63956_ok,t63957_ok,t63958_ok]
  decide +kernel
def t32792 : CertTree := (.dual 20 [(1,p 0x2a520e44731439881cc3162882),(1,p 0x15290722398a18c4122082),(1,p 0x1529071e398a18c4122082)] [])
theorem t32792_ok : checkTreeNode 11 72 8 [2,0,1,7,6,0,3,0,4,5] [] [] t32792 = true := by
  decide +kernel
def t32791 : CertTree := (.conflictDup 0 2 8 10)
theorem t32791_ok : checkTreeNode 11 72 8 [2,7,1,0,6,0,3,0,4,5] [] [] t32791 = true := by
  decide +kernel
def t32790 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32790_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,3,0,4,5] [7] [] t32790 = true := by
  decide +kernel
def t32789 : CertTree := (.branch false t63950 [(1,t63951),(4,t63952),(5,t63953),(7,t63954)])
theorem t32789_ok : checkTreeNode 11 72 8 [2,0,1,6,0,0,3,0,4,5] [] [] t32789 = true := by
  dsimp only [t32789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63950_ok,t63951_ok,t63952_ok,t63953_ok,t63954_ok]
  decide +kernel
def t32788 : CertTree := (.conflictDup 6 8 8 10)
theorem t32788_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,3,7,4,6] [] [] t32788 = true := by
  decide +kernel
def t32787 : CertTree := (.dual 10000 [(714,p 0x2a520e290612828f1c83162882),(715,p 0x990838910830e1882),(357,p 0xe1882)] [])
theorem t32787_ok : checkTreeNode 11 72 8 [2,0,1,0,7,5,3,0,4,6] [] [] t32787 = true := by
  decide +kernel
def t32786 : CertTree := (.conflictDup 2 4 5 7)
theorem t32786_ok : checkTreeNode 11 72 8 [2,0,1,7,0,5,3,0,4,6] [] [] t32786 = true := by
  decide +kernel
def t32785 : CertTree := (.conflictDup 0 3 8 10)
theorem t32785_ok : checkTreeNode 11 72 8 [2,7,1,0,0,5,3,0,4,6] [] [] t32785 = true := by
  decide +kernel
def t32784 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t32784_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,3,0,4,6] [7] [] t32784 = true := by
  decide +kernel
def t32783 : CertTree := (.conflictDup 6 8 8 10)
theorem t32783_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,3,7,4,6] [] [] t32783 = true := by
  decide +kernel
def t32782 : CertTree := (.conflictDup 5 7 8 10)
theorem t32782_ok : checkTreeNode 11 72 8 [2,0,1,0,5,7,3,0,4,6] [] [] t32782 = true := by
  decide +kernel
def t32781 : CertTree := (.dual 8 [(1,p 0x2a520e3c731439881cc3162882)] [])
theorem t32781_ok : checkTreeNode 11 72 8 [2,0,1,7,5,0,3,0,4,6] [] [] t32781 = true := by
  decide +kernel
def t32780 : CertTree := (.conflictDup 0 3 8 10)
theorem t32780_ok : checkTreeNode 11 72 8 [2,7,1,0,5,0,3,0,4,6] [] [] t32780 = true := by
  decide +kernel
def t32779 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32779_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,3,0,4,6] [7] [] t32779 = true := by
  decide +kernel
def t32778 : CertTree := (.branch false t63945 [(1,t63946),(3,t63947),(4,t63948),(7,t63949)])
theorem t32778_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,3,0,6,5] [] [] t32778 = true := by
  dsimp only [t32778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63945_ok,t63946_ok,t63947_ok,t63948_ok,t63949_ok]
  decide +kernel
def t32777 : CertTree := (.branch false t63940 [(1,t63941),(3,t63942),(4,t63943),(7,t63944)])
theorem t32777_ok : checkTreeNode 11 72 8 [2,0,1,0,0,4,3,0,5,6] [] [] t32777 = true := by
  dsimp only [t32777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63940_ok,t63941_ok,t63942_ok,t63943_ok,t63944_ok]
  decide +kernel
def t32776 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32776_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,3,7,6,5] [] [] t32776 = true := by
  decide +kernel
def t32775 : CertTree := (.conflictDup 4 6 8 10)
theorem t32775_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,3,0,6,5] [] [] t32775 = true := by
  decide +kernel
def t32774 : CertTree := (.conflictDup 3 5 8 10)
theorem t32774_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,3,0,6,5] [] [] t32774 = true := by
  decide +kernel
def t32773 : CertTree := (.advance 1 3 t63939)
theorem t32773_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,3,0,6,5] [] [] t32773 = true := by
  dsimp only [t32773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63939_ok]
  decide +kernel
def t32772 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32772_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,3,0,6,5] [7] [] t32772 = true := by
  decide +kernel
def t32771 : CertTree := (.advance 0 2 t63938)
theorem t32771_ok : checkTreeNode 11 72 8 [2,6,1,0,4,0,3,0,0,5] [] [] t32771 = true := by
  dsimp only [t32771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63938_ok]
  decide +kernel
def t32770 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32770_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,3,7,5,6] [] [] t32770 = true := by
  decide +kernel
def t32769 : CertTree := (.conflictDup 4 6 8 10)
theorem t32769_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,3,0,5,6] [] [] t32769 = true := by
  decide +kernel
def t32768 : CertTree := (.conflictDup 3 5 8 10)
theorem t32768_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,3,0,5,6] [] [] t32768 = true := by
  decide +kernel
def t32767 : CertTree := (.advance 1 3 t63937)
theorem t32767_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,3,0,5,6] [] [] t32767 = true := by
  dsimp only [t32767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63937_ok]
  decide +kernel
def t32766 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32766_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,3,0,5,6] [7] [] t32766 = true := by
  decide +kernel
def t14034 : CertTree := (.conflictDup 6 8 8 10)
theorem t14034_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,3,6,4,5] [] [] t14034 = true := by
  decide +kernel
def t14033 : CertTree := (.conflictDup 5 7 8 10)
theorem t14033_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,3,0,4,5] [] [] t14033 = true := by
  decide +kernel
def t14032 : CertTree := (.branch false t32790 [(1,t32791),(3,t32792),(5,t32793),(7,t32794)])
theorem t14032_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,3,0,4,5] [] [] t14032 = true := by
  dsimp only [t14032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32790_ok,t32791_ok,t32792_ok,t32793_ok,t32794_ok]
  decide +kernel
def t14031 : CertTree := (.advance 2 4 t32789)
theorem t14031_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,3,0,4,5] [] [] t14031 = true := by
  dsimp only [t14031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32789_ok]
  decide +kernel
def t14030 : CertTree := (.conflictDup 0 3 8 10)
theorem t14030_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,3,0,4,5] [] [] t14030 = true := by
  decide +kernel
def t14029 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14029_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,3,0,4,5] [6] [] t14029 = true := by
  decide +kernel
def t14028 : CertTree := (.branch false t32784 [(1,t32785),(3,t32786),(4,t32787),(7,t32788)])
theorem t14028_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,3,0,4,6] [] [] t14028 = true := by
  dsimp only [t14028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32784_ok,t32785_ok,t32786_ok,t32787_ok,t32788_ok]
  decide +kernel
def t14027 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14027_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,3,6,4,0] [] [] t14027 = true := by
  decide +kernel
def t14026 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t14026_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,3,0,4,0] [] [] t14026 = true := by
  decide +kernel
def t14025 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t14025_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,3,0,4,0] [] [] t14025 = true := by
  decide +kernel
def t14024 : CertTree := (.conflictDup 0 2 5 7)
theorem t14024_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,3,0,4,0] [] [] t14024 = true := by
  decide +kernel
def t14023 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14023_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,3,0,4,0] [6] [] t14023 = true := by
  decide +kernel
def t14022 : CertTree := (.branch false t32779 [(1,t32780),(3,t32781),(5,t32782),(7,t32783)])
theorem t14022_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,3,0,4,6] [] [] t14022 = true := by
  dsimp only [t14022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32779_ok,t32780_ok,t32781_ok,t32782_ok,t32783_ok]
  decide +kernel
def t14021 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14021_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,3,6,4,0] [] [] t14021 = true := by
  decide +kernel
def t14020 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t14020_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,3,0,4,0] [] [] t14020 = true := by
  decide +kernel
def t14019 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4c731439881cc3162882),(1153,p 0xa94a495250722318a18c4122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t14019_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,3,0,4,0] [] [] t14019 = true := by
  decide +kernel
def t14018 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t14018_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,3,0,4,0] [] [] t14018 = true := by
  decide +kernel
def t14017 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14017_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,3,0,4,0] [6] [] t14017 = true := by
  decide +kernel
def t14016 : CertTree := (.advance 5 7 t32778)
theorem t14016_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,3,0,6,5] [] [] t14016 = true := by
  dsimp only [t14016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32778_ok]
  decide +kernel
def t14015 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14015_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,3,6,0,5] [] [] t14015 = true := by
  decide +kernel
def t14014 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14014_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,3,0,0,5] [] [] t14014 = true := by
  decide +kernel
def t14013 : CertTree := (.conflictDup 2 4 5 7)
theorem t14013_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,3,0,0,5] [] [] t14013 = true := by
  decide +kernel
def t14012 : CertTree := (.conflictDup 1 3 5 7)
theorem t14012_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,3,0,0,5] [] [] t14012 = true := by
  decide +kernel
def t14011 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t14011_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,3,0,0,5] [6] [] t14011 = true := by
  decide +kernel
def t14010 : CertTree := (.advance 5 7 t32777)
theorem t14010_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,3,0,5,6] [] [] t14010 = true := by
  dsimp only [t14010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32777_ok]
  decide +kernel
def t14009 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14009_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,3,6,5,0] [] [] t14009 = true := by
  decide +kernel
def t14008 : CertTree := (.dual 10005 [(556,p 0x1529492a520e290610828f1c831a2082),(1111,p 0xa94a49321071083091083121882),(4444,p 0x5294)] [])
theorem t14008_ok : checkTreeNode 11 72 7 [2,0,1,0,6,4,3,0,5,0] [] [] t14008 = true := by
  decide +kernel
def t14007 : CertTree := (.conflictDup 2 4 5 7)
theorem t14007_ok : checkTreeNode 11 72 7 [2,0,1,6,0,4,3,0,5,0] [] [] t14007 = true := by
  decide +kernel
def t14006 : CertTree := (.conflictDup 1 3 5 7)
theorem t14006_ok : checkTreeNode 11 72 7 [2,6,1,0,0,4,3,0,5,0] [] [] t14006 = true := by
  decide +kernel
def t14005 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14005_ok : checkTreeNode 11 72 7 [2,0,1,0,0,4,3,0,5,0] [6] [] t14005 = true := by
  decide +kernel
def t14004 : CertTree := (.branch false t32772 [(1,t32773),(3,t32774),(5,t32775),(7,t32776)])
theorem t14004_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,3,0,6,5] [] [] t14004 = true := by
  dsimp only [t14004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32772_ok,t32773_ok,t32774_ok,t32775_ok,t32776_ok]
  decide +kernel
def t14003 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628b1483162882),(834,p 0xa94940a49c890628b14830e1882)] [])
theorem t14003_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,3,6,0,5] [] [] t14003 = true := by
  decide +kernel
def t14002 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14002_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,3,0,0,5] [] [] t14002 = true := by
  decide +kernel
def t14001 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(2,p 0x4a52)] [])
theorem t14001_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,3,0,0,5] [] [] t14001 = true := by
  decide +kernel
def t14000 : CertTree := (.advance 1 3 t32771)
theorem t14000_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,3,0,0,5] [] [] t14000 = true := by
  dsimp only [t14000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32771_ok]
  decide +kernel
def t13999 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t13999_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,3,0,0,5] [6] [] t13999 = true := by
  decide +kernel
def t13998 : CertTree := (.branch false t32766 [(1,t32767),(3,t32768),(5,t32769),(7,t32770)])
theorem t13998_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,3,0,5,6] [] [] t13998 = true := by
  dsimp only [t13998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32766_ok,t32767_ok,t32768_ok,t32769_ok,t32770_ok]
  decide +kernel
def t13997 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t13997_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,3,6,5,0] [] [] t13997 = true := by
  decide +kernel
def t13996 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t13996_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,3,0,5,0] [] [] t13996 = true := by
  decide +kernel
def t13995 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4c731439881cc3162882),(1153,p 0xa94a495250722318a18c4122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t13995_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,3,0,5,0] [] [] t13995 = true := by
  decide +kernel
def t13994 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t13994_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,3,0,5,0] [] [] t13994 = true := by
  decide +kernel
def t13993 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t13993_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,3,0,5,0] [6] [] t13993 = true := by
  decide +kernel
def t4603 : CertTree := (.branch false t14029 [(1,t14030),(3,t14031),(4,t14032),(5,t14033),(7,t14034)])
theorem t4603_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,3,0,4,5] [] [] t4603 = true := by
  dsimp only [t4603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14029_ok,t14030_ok,t14031_ok,t14032_ok,t14033_ok,t14034_ok]
  decide +kernel
def t4602 : CertTree := (.dual 9998 [(247,p 0x2a5292294814a39344d1483162882),(185,p 0x2a5292294814a39344b1483162882),(617,p 0x2a5292294814a39344b1483122082),(247,p 0x2a5292294814a39144b1483122082),(185,p 0x2a5292294814a3913cb1483122082),(62,p 0x529414a50e1882)] [])
theorem t4602_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,3,5,4,0] [] [] t4602 = true := by
  decide +kernel
def t4601 : CertTree := (.branch false t14023 [(1,t14024),(3,t14025),(4,t14026),(7,t14027),(9,t14028)])
theorem t4601_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,3,0,4,0] [] [] t4601 = true := by
  dsimp only [t4601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14023_ok,t14024_ok,t14025_ok,t14026_ok,t14027_ok,t14028_ok]
  decide +kernel
def t4600 : CertTree := (.branch false t14017 [(1,t14018),(3,t14019),(5,t14020),(7,t14021),(9,t14022)])
theorem t4600_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,3,0,4,0] [] [] t4600 = true := by
  dsimp only [t4600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14017_ok,t14018_ok,t14019_ok,t14020_ok,t14021_ok,t14022_ok]
  decide +kernel
def t4599 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t4599_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,3,0,4,0] [] [] t4599 = true := by
  decide +kernel
def t4598 : CertTree := (.dual 10000 [(769,p 0x2a529254941c89e58a41852082102),(769,p 0x2a52924c941c79e58841842082102),(770,p 0x2a529244841c7962108),(769,p 0x529421081e294a),(769,p 0xa528294a),(3077,p 0x5294)] [])
theorem t4598_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,3,0,4,0] [] [] t4598 = true := by
  decide +kernel
def t4597 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t4597_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,3,0,4,0] [5] [] t4597 = true := by
  decide +kernel
def t4596 : CertTree := (.branch false t14011 [(1,t14012),(3,t14013),(4,t14014),(7,t14015),(8,t14016)])
theorem t4596_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,3,0,0,5] [] [] t4596 = true := by
  dsimp only [t4596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14011_ok,t14012_ok,t14013_ok,t14014_ok,t14015_ok,t14016_ok]
  decide +kernel
def t4595 : CertTree := (.branch false t14005 [(1,t14006),(3,t14007),(4,t14008),(7,t14009),(9,t14010)])
theorem t4595_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,3,0,5,0] [] [] t4595 = true := by
  dsimp only [t4595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14005_ok,t14006_ok,t14007_ok,t14008_ok,t14009_ok,t14010_ok]
  decide +kernel
def t4594 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c4a4c44d1483162882),(185,p 0x2aa94940a49c4a4c44b1483162882),(617,p 0x2aa94940a49c4a4c44b1483122082),(247,p 0x1554a4a0524e44b1483122082),(185,p 0x1554a4a0524e3cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t4594_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,3,5,0,0] [] [] t4594 = true := by
  decide +kernel
def t4593 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4593_ok : checkTreeNode 11 72 6 [2,0,1,0,5,4,3,0,0,0] [] [] t4593 = true := by
  decide +kernel
def t4592 : CertTree := (.dual 10001 [(159,p 0x2aaaa520e29061e39481ca31e3882),(952,p 0x2aaaa520e29061e394818a3122082),(1111,p 0x1525290a1082),(2857,p 0x5294)] [])
theorem t4592_ok : checkTreeNode 11 72 6 [2,0,1,5,0,4,3,0,0,0] [] [] t4592 = true := by
  decide +kernel
def t4591 : CertTree := (.conflictDup 0 2 5 7)
theorem t4591_ok : checkTreeNode 11 72 6 [2,5,1,0,0,4,3,0,0,0] [] [] t4591 = true := by
  decide +kernel
def t4590 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f1883162882),(2,p 0x55554a41c420c3cd1483122082),(2,p 0x2aa94840d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t4590_ok : checkTreeNode 11 72 6 [2,0,1,0,0,4,3,0,0,0] [5] [] t4590 = true := by
  decide +kernel
def t4589 : CertTree := (.branch false t13999 [(1,t14000),(3,t14001),(5,t14002),(7,t14003),(8,t14004)])
theorem t4589_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,3,0,0,5] [] [] t4589 = true := by
  dsimp only [t4589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13999_ok,t14000_ok,t14001_ok,t14002_ok,t14003_ok,t14004_ok]
  decide +kernel
def t4588 : CertTree := (.branch false t13993 [(1,t13994),(3,t13995),(5,t13996),(7,t13997),(9,t13998)])
theorem t4588_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,3,0,5,0] [] [] t4588 = true := by
  dsimp only [t4588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13993_ok,t13994_ok,t13995_ok,t13996_ok,t13997_ok,t13998_ok]
  decide +kernel
def t4587 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4587_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,3,5,0,0] [] [] t4587 = true := by
  decide +kernel
def t4586 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4586_ok : checkTreeNode 11 72 6 [2,0,1,0,4,5,3,0,0,0] [] [] t4586 = true := by
  decide +kernel
def t4585 : CertTree := (.dual 10000 [(263,p 0x2aaaa520e4c731439881cc3162882),(921,p 0x2aaaa520e446314318818c3122082),(132,p 0x2aaaa4a0e3c6314318818c3122082),(263,p 0x2aaa6420e1cc6122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t4585_ok : checkTreeNode 11 72 6 [2,0,1,5,4,0,3,0,0,0] [] [] t4585 = true := by
  decide +kernel
def t4584 : CertTree := (.dual 10000 [(769,p 0x2aaaa4a0e44731458a41852082102),(769,p 0x2aaa64a0e3c731458841842082102),(770,p 0xaaa89083873182108),(769,p 0x154c8420398c),(769,p 0x2a4a52),(3077,p 0x5294)] [])
theorem t4584_ok : checkTreeNode 11 72 6 [2,5,1,0,4,0,3,0,0,0] [] [] t4584 = true := by
  decide +kernel
def t4583 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t4583_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,3,0,0,0] [5] [] t4583 = true := by
  decide +kernel
def t1158 : CertTree := (.branch false t4597 [(1,t4598),(3,t4599),(4,t4600),(5,t4601),(7,t4602),(9,t4603)])
theorem t1158_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,3,0,4,0] [] [] t1158 = true := by
  dsimp only [t1158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4597_ok,t4598_ok,t4599_ok,t4600_ok,t4601_ok,t4602_ok,t4603_ok]
  decide +kernel
def t1157 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t1157_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,3,4,0,0] [] [] t1157 = true := by
  decide +kernel
def t1156 : CertTree := (.branch false t4590 [(1,t4591),(3,t4592),(4,t4593),(7,t4594),(8,t4595),(9,t4596)])
theorem t1156_ok : checkTreeNode 11 72 5 [2,0,1,0,0,4,3,0,0,0] [] [] t1156 = true := by
  dsimp only [t1156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4590_ok,t4591_ok,t4592_ok,t4593_ok,t4594_ok,t4595_ok,t4596_ok]
  decide +kernel
def t1155 : CertTree := (.branch false t4583 [(1,t4584),(3,t4585),(5,t4586),(7,t4587),(8,t4588),(9,t4589)])
theorem t1155_ok : checkTreeNode 11 72 5 [2,0,1,0,4,0,3,0,0,0] [] [] t1155 = true := by
  dsimp only [t1155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4583_ok,t4584_ok,t4585_ok,t4586_ok,t4587_ok,t4588_ok,t4589_ok]
  decide +kernel
end Pure11L72
