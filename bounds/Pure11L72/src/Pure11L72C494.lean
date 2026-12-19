import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229168 : CertTree := (.conflictDup 1 4 7 9)
theorem t229168_ok : checkTreeNode 11 72 17 [1,9,4,8,3,0,6,16,5,2] [] [] t229168 = true := by
  decide +kernel
def t229167 : CertTree := (.conflictDup 0 4 5 7)
theorem t229167_ok : checkTreeNode 11 72 17 [1,9,4,8,3,16,6,0,5,2] [] [] t229167 = true := by
  decide +kernel
def t229166 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t229166_ok : checkTreeNode 11 72 17 [1,9,4,8,3,0,6,0,5,2] [16] [] t229166 = true := by
  decide +kernel
def t229165 : CertTree := (.conflictDup 0 4 7 10)
theorem t229165_ok : checkTreeNode 11 72 17 [1,6,4,16,3,5,9,12,13,2] [] [] t229165 = true := by
  decide +kernel
def t229164 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229164_ok : checkTreeNode 11 72 17 [1,6,4,0,3,5,9,12,13,2] [16] [] t229164 = true := by
  decide +kernel
def t227048 : CertTree := (.branch false t229166 [(5,t229167),(7,t229168)])
theorem t227048_ok : checkTreeNode 11 72 16 [1,9,4,8,3,0,6,0,5,2] [] [] t227048 = true := by
  dsimp only [t227048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229166_ok,t229167_ok,t229168_ok]
  decide +kernel
def t227047 : CertTree := (.conflictDup 2 4 7 9)
theorem t227047_ok : checkTreeNode 11 72 16 [1,6,4,15,3,9,8,5,14,2] [] [] t227047 = true := by
  decide +kernel
def t227046 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t227046_ok : checkTreeNode 11 72 16 [1,6,4,0,3,9,8,5,14,2] [15] [] t227046 = true := by
  decide +kernel
def t227045 : CertTree := (.conflictDup 4 7 8 10)
theorem t227045_ok : checkTreeNode 11 72 16 [1,6,4,0,3,9,5,8,15,2] [] [] t227045 = true := by
  decide +kernel
def t227044 : CertTree := (.conflictDup 2 5 5 8)
theorem t227044_ok : checkTreeNode 11 72 16 [1,6,4,15,3,9,5,8,0,2] [] [] t227044 = true := by
  decide +kernel
def t227043 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t227043_ok : checkTreeNode 11 72 16 [1,6,4,0,3,9,5,8,0,2] [15] [] t227043 = true := by
  decide +kernel
def t227042 : CertTree := (.branch false t229164 [(3,t229165)])
theorem t227042_ok : checkTreeNode 11 72 16 [1,6,4,0,3,5,9,12,13,2] [] [] t227042 = true := by
  dsimp only [t227042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229164_ok,t229165_ok]
  decide +kernel
def t223018 : CertTree := (.advance 2 5 t227048)
theorem t223018_ok : checkTreeNode 11 72 15 [1,9,4,8,3,0,6,0,5,2] [] [] t223018 = true := by
  dsimp only [t223018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227048_ok]
  decide +kernel
def t223017 : CertTree := (.conflictDup 1 3 7 10)
theorem t223017_ok : checkTreeNode 11 72 15 [1,14,4,6,3,12,8,11,5,2] [] [] t223017 = true := by
  decide +kernel
def t223016 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t223016_ok : checkTreeNode 11 72 15 [1,0,4,6,3,12,8,11,5,2] [14] [] t223016 = true := by
  decide +kernel
def t223015 : CertTree := (.conflictDup 2 6 7 10)
theorem t223015_ok : checkTreeNode 11 72 15 [1,0,4,6,3,8,12,14,5,2] [] [] t223015 = true := by
  decide +kernel
def t223014 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t223014_ok : checkTreeNode 11 72 15 [1,14,4,6,3,8,12,0,5,2] [] [] t223014 = true := by
  decide +kernel
def t223013 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t223013_ok : checkTreeNode 11 72 15 [1,0,4,6,3,8,12,0,5,2] [14] [] t223013 = true := by
  decide +kernel
def t223012 : CertTree := (.branch false t227046 [(3,t227047)])
theorem t223012_ok : checkTreeNode 11 72 15 [1,6,4,0,3,9,8,5,14,2] [] [] t223012 = true := by
  dsimp only [t223012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227046_ok,t227047_ok]
  decide +kernel
def t223011 : CertTree := (.conflictDup 3 5 5 7)
theorem t223011_ok : checkTreeNode 11 72 15 [1,6,4,14,3,9,8,5,0,2] [] [] t223011 = true := by
  decide +kernel
def t223010 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t223010_ok : checkTreeNode 11 72 15 [1,6,4,0,3,9,8,5,0,2] [14] [] t223010 = true := by
  decide +kernel
def t223009 : CertTree := (.branch false t227043 [(3,t227044),(8,t227045)])
theorem t223009_ok : checkTreeNode 11 72 15 [1,6,4,0,3,9,5,8,0,2] [] [] t223009 = true := by
  dsimp only [t223009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227043_ok,t227044_ok,t227045_ok]
  decide +kernel
def t223008 : CertTree := (.conflictDup 1 4 7 10)
theorem t223008_ok : checkTreeNode 11 72 15 [1,6,4,14,3,5,12,9,13,2] [] [] t223008 = true := by
  decide +kernel
def t223007 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223007_ok : checkTreeNode 11 72 15 [1,6,4,0,3,5,12,9,13,2] [14] [] t223007 = true := by
  decide +kernel
def t223006 : CertTree := (.advance 8 10 t227042)
theorem t223006_ok : checkTreeNode 11 72 15 [1,6,4,0,3,5,9,12,13,2] [] [] t223006 = true := by
  dsimp only [t223006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227042_ok]
  decide +kernel
def t213590 : CertTree := (.advance 0 3 t223018)
theorem t213590_ok : checkTreeNode 11 72 14 [1,9,4,8,3,0,6,0,5,2] [] [] t213590 = true := by
  dsimp only [t213590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223018_ok]
  decide +kernel
def t213589 : CertTree := (.dual 10 [(1,p 0x1a3082)] [])
theorem t213589_ok : checkTreeNode 11 72 14 [1,0,4,8,3,6,10,13,5,2] [] [] t213589 = true := by
  decide +kernel
def t213588 : CertTree := (.conflictDup 1 3 3 6)
theorem t213588_ok : checkTreeNode 11 72 14 [1,13,4,8,3,6,10,0,5,2] [] [] t213588 = true := by
  decide +kernel
def t213587 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213587_ok : checkTreeNode 11 72 14 [1,0,4,8,3,6,10,0,5,2] [13] [] t213587 = true := by
  decide +kernel
def t213586 : CertTree := (.branch false t223016 [(1,t223017)])
theorem t213586_ok : checkTreeNode 11 72 14 [1,0,4,6,3,12,8,11,5,2] [] [] t213586 = true := by
  dsimp only [t213586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223016_ok,t223017_ok]
  decide +kernel
def t213585 : CertTree := (.branch false t223013 [(1,t223014),(7,t223015)])
theorem t213585_ok : checkTreeNode 11 72 14 [1,0,4,6,3,8,12,0,5,2] [] [] t213585 = true := by
  dsimp only [t213585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223013_ok,t223014_ok,t223015_ok]
  decide +kernel
def t213584 : CertTree := (.conflictDup 6 8 8 10)
theorem t213584_ok : checkTreeNode 11 72 14 [1,7,4,0,3,6,10,5,13,2] [] [] t213584 = true := by
  decide +kernel
def t213583 : CertTree := (.conflictDup 3 5 5 7)
theorem t213583_ok : checkTreeNode 11 72 14 [1,7,4,13,3,6,10,5,0,2] [] [] t213583 = true := by
  decide +kernel
def t213582 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t213582_ok : checkTreeNode 11 72 14 [1,7,4,0,3,6,10,5,0,2] [13] [] t213582 = true := by
  decide +kernel
def t213581 : CertTree := (.branch false t223010 [(3,t223011),(8,t223012)])
theorem t213581_ok : checkTreeNode 11 72 14 [1,6,4,0,3,9,8,5,0,2] [] [] t213581 = true := by
  dsimp only [t213581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223010_ok,t223011_ok,t223012_ok]
  decide +kernel
def t213580 : CertTree := (.advance 5 7 t223009)
theorem t213580_ok : checkTreeNode 11 72 14 [1,6,4,0,3,9,5,8,0,2] [] [] t213580 = true := by
  dsimp only [t213580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223009_ok]
  decide +kernel
def t213579 : CertTree := (.conflictDup 4 7 7 9)
theorem t213579_ok : checkTreeNode 11 72 14 [1,6,4,0,3,5,13,9,12,2] [] [] t213579 = true := by
  decide +kernel
def t213578 : CertTree := (.conflictDup 1 4 7 10)
theorem t213578_ok : checkTreeNode 11 72 14 [1,6,4,13,3,5,0,9,12,2] [] [] t213578 = true := by
  decide +kernel
def t213577 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t213577_ok : checkTreeNode 11 72 14 [1,6,4,0,3,5,0,9,12,2] [13] [] t213577 = true := by
  decide +kernel
def t213576 : CertTree := (.branch false t223007 [(3,t223008)])
theorem t213576_ok : checkTreeNode 11 72 14 [1,6,4,0,3,5,12,9,13,2] [] [] t213576 = true := by
  dsimp only [t213576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223007_ok,t223008_ok]
  decide +kernel
def t213575 : CertTree := (.conflictDup 3 6 6 8)
theorem t213575_ok : checkTreeNode 11 72 14 [1,6,4,13,3,5,12,9,0,2] [] [] t213575 = true := by
  decide +kernel
def t213574 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t213574_ok : checkTreeNode 11 72 14 [1,6,4,0,3,5,12,9,0,2] [13] [] t213574 = true := by
  decide +kernel
def t213573 : CertTree := (.advance 5 7 t223006)
theorem t213573_ok : checkTreeNode 11 72 14 [1,6,4,0,3,5,9,12,13,2] [] [] t213573 = true := by
  dsimp only [t213573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223006_ok]
  decide +kernel
def t213572 : CertTree := (.conflictDup 3 6 6 8)
theorem t213572_ok : checkTreeNode 11 72 14 [1,6,4,13,3,5,9,12,0,2] [] [] t213572 = true := by
  decide +kernel
def t213571 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t213571_ok : checkTreeNode 11 72 14 [1,6,4,0,3,5,9,12,0,2] [13] [] t213571 = true := by
  decide +kernel
def t194763 : CertTree := (.advance 1 3 t213590)
theorem t194763_ok : checkTreeNode 11 72 13 [1,9,4,8,3,0,6,0,5,2] [] [] t194763 = true := by
  dsimp only [t194763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213590_ok]
  decide +kernel
def t194762 : CertTree := (.branch false t213587 [(1,t213588),(7,t213589)])
theorem t194762_ok : checkTreeNode 11 72 13 [1,0,4,8,3,6,10,0,5,2] [] [] t194762 = true := by
  dsimp only [t194762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213587_ok,t213588_ok,t213589_ok]
  decide +kernel
def t194761 : CertTree := (.advance 2 5 t213586)
theorem t194761_ok : checkTreeNode 11 72 13 [1,0,4,6,3,12,8,11,5,2] [] [] t194761 = true := by
  dsimp only [t194761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213586_ok]
  decide +kernel
def t194760 : CertTree := (.conflictDup 1 3 7 9)
theorem t194760_ok : checkTreeNode 11 72 13 [1,12,4,6,3,0,8,11,5,2] [] [] t194760 = true := by
  decide +kernel
def t194759 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t194759_ok : checkTreeNode 11 72 13 [1,0,4,6,3,0,8,11,5,2] [12] [] t194759 = true := by
  decide +kernel
def t194758 : CertTree := (.conflictDup 5 7 7 10)
theorem t194758_ok : checkTreeNode 11 72 13 [1,0,4,6,3,11,8,12,5,2] [] [] t194758 = true := by
  decide +kernel
def t194757 : CertTree := (.conflictDup 1 4 4 7)
theorem t194757_ok : checkTreeNode 11 72 13 [1,12,4,6,3,11,8,0,5,2] [] [] t194757 = true := by
  decide +kernel
def t194756 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194756_ok : checkTreeNode 11 72 13 [1,0,4,6,3,11,8,0,5,2] [12] [] t194756 = true := by
  decide +kernel
def t194755 : CertTree := (.conflictDup 3 6 7 9)
theorem t194755_ok : checkTreeNode 11 72 13 [1,0,4,6,3,8,0,12,5,2] [] [] t194755 = true := by
  decide +kernel
def t194754 : CertTree := (.advance 2 5 t213585)
theorem t194754_ok : checkTreeNode 11 72 13 [1,0,4,6,3,8,12,0,5,2] [] [] t194754 = true := by
  dsimp only [t194754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213585_ok]
  decide +kernel
def t194753 : CertTree := (.conflictDup 0 3 3 6)
theorem t194753_ok : checkTreeNode 11 72 13 [1,12,4,6,3,8,0,0,5,2] [] [] t194753 = true := by
  decide +kernel
def t194752 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t194752_ok : checkTreeNode 11 72 13 [1,0,4,6,3,8,0,0,5,2] [12] [] t194752 = true := by
  decide +kernel
def t194751 : CertTree := (.branch false t213582 [(3,t213583),(8,t213584)])
theorem t194751_ok : checkTreeNode 11 72 13 [1,7,4,0,3,6,10,5,0,2] [] [] t194751 = true := by
  dsimp only [t194751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213582_ok,t213583_ok,t213584_ok]
  decide +kernel
def t194750 : CertTree := (.advance 6 8 t213581)
theorem t194750_ok : checkTreeNode 11 72 13 [1,6,4,0,3,9,8,5,0,2] [] [] t194750 = true := by
  dsimp only [t194750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213581_ok]
  decide +kernel
def t194749 : CertTree := (.advance 6 8 t213580)
theorem t194749_ok : checkTreeNode 11 72 13 [1,6,4,0,3,9,5,8,0,2] [] [] t194749 = true := by
  dsimp only [t194749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213580_ok]
  decide +kernel
def t194748 : CertTree := (.conflictDup 2 5 7 10)
theorem t194748_ok : checkTreeNode 11 72 13 [1,0,4,12,3,5,6,10,7,2] [] [] t194748 = true := by
  decide +kernel
def t194747 : CertTree := (.conflictDup 0 3 7 9)
theorem t194747_ok : checkTreeNode 11 72 13 [1,12,4,0,3,5,6,10,7,2] [] [] t194747 = true := by
  decide +kernel
def t194746 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t194746_ok : checkTreeNode 11 72 13 [1,0,4,0,3,5,6,10,7,2] [12] [] t194746 = true := by
  decide +kernel
def t194745 : CertTree := (.branch false t213577 [(3,t213578),(6,t213579)])
theorem t194745_ok : checkTreeNode 11 72 13 [1,6,4,0,3,5,0,9,12,2] [] [] t194745 = true := by
  dsimp only [t194745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213577_ok,t213578_ok,t213579_ok]
  decide +kernel
def t194744 : CertTree := (.branch false t213574 [(3,t213575),(8,t213576)])
theorem t194744_ok : checkTreeNode 11 72 13 [1,6,4,0,3,5,12,9,0,2] [] [] t194744 = true := by
  dsimp only [t194744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213574_ok,t213575_ok,t213576_ok]
  decide +kernel
def t194743 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(1666,p 0xa4a439ce)] [])
theorem t194743_ok : checkTreeNode 11 72 13 [1,6,4,12,3,5,0,9,0,2] [] [] t194743 = true := by
  decide +kernel
def t194742 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t194742_ok : checkTreeNode 11 72 13 [1,6,4,0,3,5,0,9,0,2] [12] [] t194742 = true := by
  decide +kernel
def t194741 : CertTree := (.conflictDup 5 7 8 10)
theorem t194741_ok : checkTreeNode 11 72 13 [1,6,4,0,3,5,9,0,12,2] [] [] t194741 = true := by
  decide +kernel
def t194740 : CertTree := (.branch false t213571 [(3,t213572),(8,t213573)])
theorem t194740_ok : checkTreeNode 11 72 13 [1,6,4,0,3,5,9,12,0,2] [] [] t194740 = true := by
  dsimp only [t194740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213571_ok,t213572_ok,t213573_ok]
  decide +kernel
def t194739 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t194739_ok : checkTreeNode 11 72 13 [1,6,4,12,3,5,9,0,0,2] [] [] t194739 = true := by
  decide +kernel
def t194738 : CertTree := (.dual 9998 [(714,p 0x555290714830a41478e41862083102),(715,p 0x2a4a10)] [])
theorem t194738_ok : checkTreeNode 11 72 13 [1,6,4,0,3,5,9,0,0,2] [12] [] t194738 = true := by
  decide +kernel
def t165950 : CertTree := (.advance 2 4 t194763)
theorem t165950_ok : checkTreeNode 11 72 12 [1,9,4,8,3,0,6,0,5,2] [] [] t165950 = true := by
  dsimp only [t165950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194763_ok]
  decide +kernel
def t165949 : CertTree := (.conflictDup 5 7 7 10)
theorem t165949_ok : checkTreeNode 11 72 12 [1,8,4,0,3,11,6,10,5,2] [] [] t165949 = true := by
  decide +kernel
def t165948 : CertTree := (.conflictDup 2 4 7 9)
theorem t165948_ok : checkTreeNode 11 72 12 [1,8,4,11,3,0,6,10,5,2] [] [] t165948 = true := by
  decide +kernel
def t165947 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t165947_ok : checkTreeNode 11 72 12 [1,8,4,0,3,0,6,10,5,2] [11] [] t165947 = true := by
  decide +kernel
def t165946 : CertTree := (.conflictDup 2 4 7 10)
theorem t165946_ok : checkTreeNode 11 72 12 [1,0,4,11,3,6,10,8,5,2] [] [] t165946 = true := by
  decide +kernel
def t165945 : CertTree := (.conflictDup 1 3 7 10)
theorem t165945_ok : checkTreeNode 11 72 12 [1,11,4,0,3,6,10,8,5,2] [] [] t165945 = true := by
  decide +kernel
def t165944 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t165944_ok : checkTreeNode 11 72 12 [1,0,4,0,3,6,10,8,5,2] [11] [] t165944 = true := by
  decide +kernel
def t165943 : CertTree := (.advance 2 4 t194762)
theorem t165943_ok : checkTreeNode 11 72 12 [1,0,4,8,3,6,10,0,5,2] [] [] t165943 = true := by
  dsimp only [t165943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194762_ok]
  decide +kernel
def t165942 : CertTree := (.branch false t194759 [(1,t194760),(5,t194761)])
theorem t165942_ok : checkTreeNode 11 72 12 [1,0,4,6,3,0,8,11,5,2] [] [] t165942 = true := by
  dsimp only [t165942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194759_ok,t194760_ok,t194761_ok]
  decide +kernel
def t165941 : CertTree := (.branch false t194756 [(1,t194757),(7,t194758)])
theorem t165941_ok : checkTreeNode 11 72 12 [1,0,4,6,3,11,8,0,5,2] [] [] t165941 = true := by
  dsimp only [t165941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194756_ok,t194757_ok,t194758_ok]
  decide +kernel
def t165940 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t165940_ok : checkTreeNode 11 72 12 [1,11,4,6,3,0,8,0,5,2] [] [] t165940 = true := by
  decide +kernel
def t165939 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t165939_ok : checkTreeNode 11 72 12 [1,0,4,6,3,0,8,0,5,2] [11] [] t165939 = true := by
  decide +kernel
def t165938 : CertTree := (.branch false t194752 [(1,t194753),(6,t194754),(7,t194755)])
theorem t165938_ok : checkTreeNode 11 72 12 [1,0,4,6,3,8,0,0,5,2] [] [] t165938 = true := by
  dsimp only [t165938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194752_ok,t194753_ok,t194754_ok,t194755_ok]
  decide +kernel
def t165937 : CertTree := (.advance 0 3 t194751)
theorem t165937_ok : checkTreeNode 11 72 12 [1,7,4,0,3,6,10,5,0,2] [] [] t165937 = true := by
  dsimp only [t165937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194751_ok]
  decide +kernel
def t165936 : CertTree := (.advance 4 6 t194750)
theorem t165936_ok : checkTreeNode 11 72 12 [1,6,4,0,3,9,8,5,0,2] [] [] t165936 = true := by
  dsimp only [t165936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194750_ok]
  decide +kernel
def t165935 : CertTree := (.advance 4 6 t194749)
theorem t165935_ok : checkTreeNode 11 72 12 [1,6,4,0,3,9,5,8,0,2] [] [] t165935 = true := by
  dsimp only [t165935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194749_ok]
  decide +kernel
def t165934 : CertTree := (.branch false t194746 [(1,t194747),(3,t194748)])
theorem t165934_ok : checkTreeNode 11 72 12 [1,0,4,0,3,5,6,10,7,2] [] [] t165934 = true := by
  dsimp only [t165934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194746_ok,t194747_ok,t194748_ok]
  decide +kernel
def t165933 : CertTree := (.branch false t194742 [(3,t194743),(6,t194744),(8,t194745)])
theorem t165933_ok : checkTreeNode 11 72 12 [1,6,4,0,3,5,0,9,0,2] [] [] t165933 = true := by
  dsimp only [t165933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194742_ok,t194743_ok,t194744_ok,t194745_ok]
  decide +kernel
def t165932 : CertTree := (.branch false t194738 [(3,t194739),(7,t194740),(8,t194741)])
theorem t165932_ok : checkTreeNode 11 72 12 [1,6,4,0,3,5,9,0,0,2] [] [] t165932 = true := by
  dsimp only [t165932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194738_ok,t194739_ok,t194740_ok,t194741_ok]
  decide +kernel
def t129325 : CertTree := (.conflictDup 4 7 7 10)
theorem t129325_ok : checkTreeNode 11 72 11 [1,0,4,9,3,8,6,10,5,2] [] [] t129325 = true := by
  decide +kernel
def t129324 : CertTree := (.conflictDup 1 3 5 7)
theorem t129324_ok : checkTreeNode 11 72 11 [1,10,4,9,3,8,6,0,5,2] [] [] t129324 = true := by
  decide +kernel
def t129323 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t129323_ok : checkTreeNode 11 72 11 [1,0,4,9,3,8,6,0,5,2] [10] [] t129323 = true := by
  decide +kernel
def t129322 : CertTree := (.advance 3 5 t165950)
theorem t129322_ok : checkTreeNode 11 72 11 [1,9,4,8,3,0,6,0,5,2] [] [] t129322 = true := by
  dsimp only [t129322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165950_ok]
  decide +kernel
def t129321 : CertTree := (.branch false t165947 [(3,t165948),(5,t165949)])
theorem t129321_ok : checkTreeNode 11 72 11 [1,8,4,0,3,0,6,10,5,2] [] [] t129321 = true := by
  dsimp only [t129321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165947_ok,t165948_ok,t165949_ok]
  decide +kernel
def t129320 : CertTree := (.conflictDup 0 3 4 6)
theorem t129320_ok : checkTreeNode 11 72 11 [1,8,4,0,3,10,6,0,5,2] [] [] t129320 = true := by
  decide +kernel
def t129319 : CertTree := (.conflictDup 0 3 3 5)
theorem t129319_ok : checkTreeNode 11 72 11 [1,8,4,10,3,0,6,0,5,2] [] [] t129319 = true := by
  decide +kernel
def t129318 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t129318_ok : checkTreeNode 11 72 11 [1,8,4,0,3,0,6,0,5,2] [10] [] t129318 = true := by
  decide +kernel
def t129317 : CertTree := (.branch false t165944 [(1,t165945),(3,t165946)])
theorem t129317_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,10,8,5,2] [] [] t129317 = true := by
  dsimp only [t129317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165944_ok,t165945_ok,t165946_ok]
  decide +kernel
def t129316 : CertTree := (.conflictDup 3 5 7 9)
theorem t129316_ok : checkTreeNode 11 72 11 [1,0,4,10,3,6,0,8,5,2] [] [] t129316 = true := by
  decide +kernel
def t129315 : CertTree := (.conflictDup 0 3 7 10)
theorem t129315_ok : checkTreeNode 11 72 11 [1,10,4,0,3,6,0,8,5,2] [] [] t129315 = true := by
  decide +kernel
def t129314 : CertTree := (.dual 5000 [(156,p 0x1528e610728d18830e1882),(625,p 0x111ce60e728d14830e1882),(469,p 0x1e39cc14840e1882)] [])
theorem t129314_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,0,8,5,2] [10] [] t129314 = true := by
  decide +kernel
def t129313 : CertTree := (.conflictDup 4 7 7 10)
theorem t129313_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,8,10,5,2] [] [] t129313 = true := by
  decide +kernel
def t129312 : CertTree := (.conflictDup 2 4 5 7)
theorem t129312_ok : checkTreeNode 11 72 11 [1,0,4,10,3,6,8,0,5,2] [] [] t129312 = true := by
  decide +kernel
def t129311 : CertTree := (.conflictDup 1 3 5 7)
theorem t129311_ok : checkTreeNode 11 72 11 [1,10,4,0,3,6,8,0,5,2] [] [] t129311 = true := by
  decide +kernel
def t129310 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t129310_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,8,0,5,2] [10] [] t129310 = true := by
  decide +kernel
def t129309 : CertTree := (.conflictDup 3 6 7 10)
theorem t129309_ok : checkTreeNode 11 72 11 [1,0,4,8,3,6,0,10,5,2] [] [] t129309 = true := by
  decide +kernel
def t129308 : CertTree := (.advance 3 5 t165943)
theorem t129308_ok : checkTreeNode 11 72 11 [1,0,4,8,3,6,10,0,5,2] [] [] t129308 = true := by
  dsimp only [t129308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165943_ok]
  decide +kernel
def t129307 : CertTree := (.conflictDup 0 2 3 5)
theorem t129307_ok : checkTreeNode 11 72 11 [1,10,4,8,3,6,0,0,5,2] [] [] t129307 = true := by
  decide +kernel
def t129306 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t129306_ok : checkTreeNode 11 72 11 [1,0,4,8,3,6,0,0,5,2] [10] [] t129306 = true := by
  decide +kernel
def t129305 : CertTree := (.branch false t165939 [(1,t165940),(5,t165941),(7,t165942)])
theorem t129305_ok : checkTreeNode 11 72 11 [1,0,4,6,3,0,8,0,5,2] [] [] t129305 = true := by
  dsimp only [t129305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165939_ok,t165940_ok,t165941_ok,t165942_ok]
  decide +kernel
def t129304 : CertTree := (.advance 4 6 t165938)
theorem t129304_ok : checkTreeNode 11 72 11 [1,0,4,6,3,8,0,0,5,2] [] [] t129304 = true := by
  dsimp only [t129304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165938_ok]
  decide +kernel
def t129303 : CertTree := (.conflictDup 0 3 8 10)
theorem t129303_ok : checkTreeNode 11 72 11 [1,7,4,0,3,6,0,5,10,2] [] [] t129303 = true := by
  decide +kernel
def t129302 : CertTree := (.advance 1 3 t165937)
theorem t129302_ok : checkTreeNode 11 72 11 [1,7,4,0,3,6,10,5,0,2] [] [] t129302 = true := by
  dsimp only [t129302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165937_ok]
  decide +kernel
def t129301 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t129301_ok : checkTreeNode 11 72 11 [1,7,4,10,3,6,0,5,0,2] [] [] t129301 = true := by
  decide +kernel
def t129300 : CertTree := (.dual 9999 [(833,p 0x54a4a0a90730839468c41852082902),(1667,p 0x14948739c2108),(1667,p 0x94a439ce)] [])
theorem t129300_ok : checkTreeNode 11 72 11 [1,7,4,0,3,6,0,5,0,2] [10] [] t129300 = true := by
  decide +kernel
def t129299 : CertTree := (.advance 0 3 t165936)
theorem t129299_ok : checkTreeNode 11 72 11 [1,6,4,0,3,9,8,5,0,2] [] [] t129299 = true := by
  dsimp only [t129299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165936_ok]
  decide +kernel
def t129298 : CertTree := (.advance 0 3 t165935)
theorem t129298_ok : checkTreeNode 11 72 11 [1,6,4,0,3,9,5,8,0,2] [] [] t129298 = true := by
  dsimp only [t129298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165935_ok]
  decide +kernel
def t129297 : CertTree := (.conflictDup 5 7 7 10)
theorem t129297_ok : checkTreeNode 11 72 11 [1,0,4,0,3,5,10,6,7,2] [] [] t129297 = true := by
  decide +kernel
def t129296 : CertTree := (.conflictDup 3 5 7 9)
theorem t129296_ok : checkTreeNode 11 72 11 [1,0,4,10,3,5,0,6,7,2] [] [] t129296 = true := by
  decide +kernel
def t129295 : CertTree := (.conflictDup 0 3 7 10)
theorem t129295_ok : checkTreeNode 11 72 11 [1,10,4,0,3,5,0,6,7,2] [] [] t129295 = true := by
  decide +kernel
def t129294 : CertTree := (.dual 5000 [(156,p 0x1528e610728d18830e1882),(625,p 0x111ce60e728d14830e1882),(469,p 0x1e39cc14840e1882)] [])
theorem t129294_ok : checkTreeNode 11 72 11 [1,0,4,0,3,5,0,6,7,2] [10] [] t129294 = true := by
  decide +kernel
def t129293 : CertTree := (.advance 5 7 t165934)
theorem t129293_ok : checkTreeNode 11 72 11 [1,0,4,0,3,5,6,10,7,2] [] [] t129293 = true := by
  dsimp only [t129293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165934_ok]
  decide +kernel
def t129292 : CertTree := (.conflictDup 2 4 4 7)
theorem t129292_ok : checkTreeNode 11 72 11 [1,0,4,10,3,5,6,0,7,2] [] [] t129292 = true := by
  decide +kernel
def t129291 : CertTree := (.conflictDup 0 2 5 7)
theorem t129291_ok : checkTreeNode 11 72 11 [1,10,4,0,3,5,6,0,7,2] [] [] t129291 = true := by
  decide +kernel
def t129290 : CertTree := (.dual 10000 [(714,p 0x2a520e290610828f1c83122082),(1429,p 0x890838910830e1882)] [])
theorem t129290_ok : checkTreeNode 11 72 11 [1,0,4,0,3,5,6,0,7,2] [10] [] t129290 = true := by
  decide +kernel
def t129289 : CertTree := (.advance 0 3 t165933)
theorem t129289_ok : checkTreeNode 11 72 11 [1,6,4,0,3,5,0,9,0,2] [] [] t129289 = true := by
  dsimp only [t129289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165933_ok]
  decide +kernel
def t129288 : CertTree := (.advance 0 3 t165932)
theorem t129288_ok : checkTreeNode 11 72 11 [1,6,4,0,3,5,9,0,0,2] [] [] t129288 = true := by
  dsimp only [t129288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165932_ok]
  decide +kernel
def t89784 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t89784_ok : checkTreeNode 11 72 10 [1,0,4,0,3,9,8,6,5,2] [] [] t89784 = true := by
  decide +kernel
def t89783 : CertTree := (.conflictDup 2 4 7 10)
theorem t89783_ok : checkTreeNode 11 72 10 [1,0,4,9,3,0,8,6,5,2] [] [] t89783 = true := by
  decide +kernel
def t89782 : CertTree := (.conflictDup 1 3 7 10)
theorem t89782_ok : checkTreeNode 11 72 10 [1,9,4,0,3,0,8,6,5,2] [] [] t89782 = true := by
  decide +kernel
def t89781 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t89781_ok : checkTreeNode 11 72 10 [1,0,4,0,3,0,8,6,5,2] [9] [] t89781 = true := by
  decide +kernel
def t89780 : CertTree := (.conflictDup 5 7 7 10)
theorem t89780_ok : checkTreeNode 11 72 10 [1,0,4,0,3,9,6,8,5,2] [] [] t89780 = true := by
  decide +kernel
def t89779 : CertTree := (.conflictDup 2 4 7 9)
theorem t89779_ok : checkTreeNode 11 72 10 [1,0,4,9,3,0,6,8,5,2] [] [] t89779 = true := by
  decide +kernel
def t89778 : CertTree := (.conflictDup 1 3 7 9)
theorem t89778_ok : checkTreeNode 11 72 10 [1,9,4,0,3,0,6,8,5,2] [] [] t89778 = true := by
  decide +kernel
def t89777 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t89777_ok : checkTreeNode 11 72 10 [1,0,4,0,3,0,6,8,5,2] [9] [] t89777 = true := by
  decide +kernel
def t89776 : CertTree := (.conflictDup 5 7 7 9)
theorem t89776_ok : checkTreeNode 11 72 10 [1,0,4,0,3,8,6,9,5,2] [] [] t89776 = true := by
  decide +kernel
def t89775 : CertTree := (.branch false t129323 [(1,t129324),(7,t129325)])
theorem t89775_ok : checkTreeNode 11 72 10 [1,0,4,9,3,8,6,0,5,2] [] [] t89775 = true := by
  dsimp only [t89775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129323_ok,t129324_ok,t129325_ok]
  decide +kernel
def t89774 : CertTree := (.conflictDup 0 3 5 7)
theorem t89774_ok : checkTreeNode 11 72 10 [1,9,4,0,3,8,6,0,5,2] [] [] t89774 = true := by
  decide +kernel
def t89773 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t89773_ok : checkTreeNode 11 72 10 [1,0,4,0,3,8,6,0,5,2] [9] [] t89773 = true := by
  decide +kernel
def t89772 : CertTree := (.conflictDup 2 5 6 8)
theorem t89772_ok : checkTreeNode 11 72 10 [1,0,4,8,3,0,6,9,5,2] [] [] t89772 = true := by
  decide +kernel
def t89771 : CertTree := (.conflictDup 2 5 5 7)
theorem t89771_ok : checkTreeNode 11 72 10 [1,0,4,8,3,9,6,0,5,2] [] [] t89771 = true := by
  decide +kernel
def t89770 : CertTree := (.advance 0 2 t129322)
theorem t89770_ok : checkTreeNode 11 72 10 [1,9,4,8,3,0,6,0,5,2] [] [] t89770 = true := by
  dsimp only [t89770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129322_ok]
  decide +kernel
def t89769 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t89769_ok : checkTreeNode 11 72 10 [1,0,4,8,3,0,6,0,5,2] [9] [] t89769 = true := by
  decide +kernel
def t89768 : CertTree := (.branch false t129318 [(3,t129319),(5,t129320),(7,t129321)])
theorem t89768_ok : checkTreeNode 11 72 10 [1,8,4,0,3,0,6,0,5,2] [] [] t89768 = true := by
  dsimp only [t89768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129318_ok,t129319_ok,t129320_ok,t129321_ok]
  decide +kernel
def t89767 : CertTree := (.branch false t129314 [(1,t129315),(3,t129316),(6,t129317)])
theorem t89767_ok : checkTreeNode 11 72 10 [1,0,4,0,3,6,0,8,5,2] [] [] t89767 = true := by
  dsimp only [t89767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129314_ok,t129315_ok,t129316_ok,t129317_ok]
  decide +kernel
def t89766 : CertTree := (.branch false t129310 [(1,t129311),(3,t129312),(7,t129313)])
theorem t89766_ok : checkTreeNode 11 72 10 [1,0,4,0,3,6,8,0,5,2] [] [] t89766 = true := by
  dsimp only [t89766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129310_ok,t129311_ok,t129312_ok,t129313_ok]
  decide +kernel
def t89765 : CertTree := (.branch false t129306 [(1,t129307),(6,t129308),(7,t129309)])
theorem t89765_ok : checkTreeNode 11 72 10 [1,0,4,8,3,6,0,0,5,2] [] [] t89765 = true := by
  dsimp only [t89765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129306_ok,t129307_ok,t129308_ok,t129309_ok]
  decide +kernel
def t89764 : CertTree := (.advance 2 4 t129305)
theorem t89764_ok : checkTreeNode 11 72 10 [1,0,4,6,3,0,8,0,5,2] [] [] t89764 = true := by
  dsimp only [t89764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129305_ok]
  decide +kernel
def t89763 : CertTree := (.advance 2 4 t129304)
theorem t89763_ok : checkTreeNode 11 72 10 [1,0,4,6,3,8,0,0,5,2] [] [] t89763 = true := by
  dsimp only [t89763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129304_ok]
  decide +kernel
def t89762 : CertTree := (.conflictDup 4 6 6 8)
theorem t89762_ok : checkTreeNode 11 72 10 [1,0,4,0,3,9,7,5,6,2] [] [] t89762 = true := by
  decide +kernel
def t89761 : CertTree := (.conflictDup 2 4 7 10)
theorem t89761_ok : checkTreeNode 11 72 10 [1,0,4,9,3,0,7,5,6,2] [] [] t89761 = true := by
  decide +kernel
def t89760 : CertTree := (.conflictDup 1 3 7 10)
theorem t89760_ok : checkTreeNode 11 72 10 [1,9,4,0,3,0,7,5,6,2] [] [] t89760 = true := by
  decide +kernel
def t89759 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t89759_ok : checkTreeNode 11 72 10 [1,0,4,0,3,0,7,5,6,2] [9] [] t89759 = true := by
  decide +kernel
def t89758 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t89758_ok : checkTreeNode 11 72 10 [1,0,4,0,3,7,9,5,6,2] [] [] t89758 = true := by
  decide +kernel
def t89757 : CertTree := (.conflictDup 2 4 7 10)
theorem t89757_ok : checkTreeNode 11 72 10 [1,0,4,9,3,7,0,5,6,2] [] [] t89757 = true := by
  decide +kernel
def t89756 : CertTree := (.conflictDup 1 3 7 10)
theorem t89756_ok : checkTreeNode 11 72 10 [1,9,4,0,3,7,0,5,6,2] [] [] t89756 = true := by
  decide +kernel
def t89755 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t89755_ok : checkTreeNode 11 72 10 [1,0,4,0,3,7,0,5,6,2] [9] [] t89755 = true := by
  decide +kernel
def t89754 : CertTree := (.branch false t129300 [(3,t129301),(6,t129302),(8,t129303)])
theorem t89754_ok : checkTreeNode 11 72 10 [1,7,4,0,3,6,0,5,0,2] [] [] t89754 = true := by
  dsimp only [t89754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129300_ok,t129301_ok,t129302_ok,t129303_ok]
  decide +kernel
def t89753 : CertTree := (.conflictDup 0 3 8 10)
theorem t89753_ok : checkTreeNode 11 72 10 [1,6,4,0,3,0,8,5,9,2] [] [] t89753 = true := by
  decide +kernel
def t89752 : CertTree := (.advance 1 3 t129299)
theorem t89752_ok : checkTreeNode 11 72 10 [1,6,4,0,3,9,8,5,0,2] [] [] t89752 = true := by
  dsimp only [t89752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129299_ok]
  decide +kernel
def t89751 : CertTree := (.conflictDup 2 4 6 8)
theorem t89751_ok : checkTreeNode 11 72 10 [1,6,4,9,3,0,8,5,0,2] [] [] t89751 = true := by
  decide +kernel
def t89750 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t89750_ok : checkTreeNode 11 72 10 [1,6,4,0,3,0,8,5,0,2] [9] [] t89750 = true := by
  decide +kernel
def t89749 : CertTree := (.conflictDup 4 6 6 8)
theorem t89749_ok : checkTreeNode 11 72 10 [1,0,4,0,3,9,5,7,6,2] [] [] t89749 = true := by
  decide +kernel
def t89748 : CertTree := (.conflictDup 2 4 7 9)
theorem t89748_ok : checkTreeNode 11 72 10 [1,0,4,9,3,0,5,7,6,2] [] [] t89748 = true := by
  decide +kernel
def t89747 : CertTree := (.conflictDup 1 3 7 9)
theorem t89747_ok : checkTreeNode 11 72 10 [1,9,4,0,3,0,5,7,6,2] [] [] t89747 = true := by
  decide +kernel
def t89746 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t89746_ok : checkTreeNode 11 72 10 [1,0,4,0,3,0,5,7,6,2] [9] [] t89746 = true := by
  decide +kernel
def t89745 : CertTree := (.conflictDup 4 7 7 9)
theorem t89745_ok : checkTreeNode 11 72 10 [1,0,4,0,3,7,5,9,6,2] [] [] t89745 = true := by
  decide +kernel
def t89744 : CertTree := (.conflictDup 3 5 5 7)
theorem t89744_ok : checkTreeNode 11 72 10 [1,0,4,9,3,7,5,0,6,2] [] [] t89744 = true := by
  decide +kernel
def t89743 : CertTree := (.conflictDup 0 2 4 6)
theorem t89743_ok : checkTreeNode 11 72 10 [1,9,4,0,3,7,5,0,6,2] [] [] t89743 = true := by
  decide +kernel
def t89742 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t89742_ok : checkTreeNode 11 72 10 [1,0,4,0,3,7,5,0,6,2] [9] [] t89742 = true := by
  decide +kernel
def t89741 : CertTree := (.conflictDup 2 5 6 8)
theorem t89741_ok : checkTreeNode 11 72 10 [1,0,4,7,3,0,5,9,6,2] [] [] t89741 = true := by
  decide +kernel
def t89740 : CertTree := (.conflictDup 2 5 5 7)
theorem t89740_ok : checkTreeNode 11 72 10 [1,0,4,7,3,9,5,0,6,2] [] [] t89740 = true := by
  decide +kernel
def t89739 : CertTree := (.conflictDup 0 2 3 5)
theorem t89739_ok : checkTreeNode 11 72 10 [1,9,4,7,3,0,5,0,6,2] [] [] t89739 = true := by
  decide +kernel
def t89738 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t89738_ok : checkTreeNode 11 72 10 [1,0,4,7,3,0,5,0,6,2] [9] [] t89738 = true := by
  decide +kernel
def t89737 : CertTree := (.conflictDup 0 3 8 10)
theorem t89737_ok : checkTreeNode 11 72 10 [1,6,4,0,3,0,5,8,9,2] [] [] t89737 = true := by
  decide +kernel
def t89736 : CertTree := (.advance 1 3 t129298)
theorem t89736_ok : checkTreeNode 11 72 10 [1,6,4,0,3,9,5,8,0,2] [] [] t89736 = true := by
  dsimp only [t89736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129298_ok]
  decide +kernel
def t89735 : CertTree := (.conflictDup 2 4 6 8)
theorem t89735_ok : checkTreeNode 11 72 10 [1,6,4,9,3,0,5,8,0,2] [] [] t89735 = true := by
  decide +kernel
def t89734 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t89734_ok : checkTreeNode 11 72 10 [1,6,4,0,3,0,5,8,0,2] [9] [] t89734 = true := by
  decide +kernel
def t89733 : CertTree := (.branch false t129294 [(1,t129295),(3,t129296),(6,t129297)])
theorem t89733_ok : checkTreeNode 11 72 10 [1,0,4,0,3,5,0,6,7,2] [] [] t89733 = true := by
  dsimp only [t89733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129294_ok,t129295_ok,t129296_ok,t129297_ok]
  decide +kernel
def t89732 : CertTree := (.conflictDup 4 7 7 9)
theorem t89732_ok : checkTreeNode 11 72 10 [1,0,4,0,3,5,7,6,9,2] [] [] t89732 = true := by
  decide +kernel
def t89731 : CertTree := (.conflictDup 2 4 6 8)
theorem t89731_ok : checkTreeNode 11 72 10 [1,0,4,9,3,5,7,6,0,2] [] [] t89731 = true := by
  decide +kernel
def t89730 : CertTree := (.conflictDup 1 3 6 8)
theorem t89730_ok : checkTreeNode 11 72 10 [1,9,4,0,3,5,7,6,0,2] [] [] t89730 = true := by
  decide +kernel
def t89729 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t89729_ok : checkTreeNode 11 72 10 [1,0,4,0,3,5,7,6,0,2] [9] [] t89729 = true := by
  decide +kernel
def t89728 : CertTree := (.branch false t129290 [(1,t129291),(3,t129292),(7,t129293)])
theorem t89728_ok : checkTreeNode 11 72 10 [1,0,4,0,3,5,6,0,7,2] [] [] t89728 = true := by
  dsimp only [t89728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129290_ok,t129291_ok,t129292_ok,t129293_ok]
  decide +kernel
def t89727 : CertTree := (.conflictDup 5 7 8 10)
theorem t89727_ok : checkTreeNode 11 72 10 [1,0,4,0,3,5,6,7,9,2] [] [] t89727 = true := by
  decide +kernel
def t89726 : CertTree := (.conflictDup 2 4 6 8)
theorem t89726_ok : checkTreeNode 11 72 10 [1,0,4,9,3,5,6,7,0,2] [] [] t89726 = true := by
  decide +kernel
def t89725 : CertTree := (.conflictDup 1 3 6 8)
theorem t89725_ok : checkTreeNode 11 72 10 [1,9,4,0,3,5,6,7,0,2] [] [] t89725 = true := by
  decide +kernel
def t89724 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t89724_ok : checkTreeNode 11 72 10 [1,0,4,0,3,5,6,7,0,2] [9] [] t89724 = true := by
  decide +kernel
def t89723 : CertTree := (.conflictDup 0 3 8 10)
theorem t89723_ok : checkTreeNode 11 72 10 [1,6,4,0,3,5,0,0,9,2] [] [] t89723 = true := by
  decide +kernel
def t89722 : CertTree := (.advance 1 3 t129289)
theorem t89722_ok : checkTreeNode 11 72 10 [1,6,4,0,3,5,0,9,0,2] [] [] t89722 = true := by
  dsimp only [t89722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129289_ok]
  decide +kernel
def t89721 : CertTree := (.advance 1 3 t129288)
theorem t89721_ok : checkTreeNode 11 72 10 [1,6,4,0,3,5,9,0,0,2] [] [] t89721 = true := by
  dsimp only [t89721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129288_ok]
  decide +kernel
def t89720 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t89720_ok : checkTreeNode 11 72 10 [1,6,4,9,3,5,0,0,0,2] [] [] t89720 = true := by
  decide +kernel
def t89719 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t89719_ok : checkTreeNode 11 72 10 [1,6,4,0,3,5,0,0,0,2] [9] [] t89719 = true := by
  decide +kernel
def t54045 : CertTree := (.branch false t89781 [(1,t89782),(3,t89783),(5,t89784)])
theorem t54045_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,8,6,5,2] [] [] t54045 = true := by
  dsimp only [t54045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89781_ok,t89782_ok,t89783_ok,t89784_ok]
  decide +kernel
def t54044 : CertTree := (.conflictDup 4 6 7 9)
theorem t54044_ok : checkTreeNode 11 72 9 [1,0,4,0,3,8,0,6,5,2] [] [] t54044 = true := by
  decide +kernel
def t54043 : CertTree := (.conflictDup 3 5 7 9)
theorem t54043_ok : checkTreeNode 11 72 9 [1,0,4,8,3,0,0,6,5,2] [] [] t54043 = true := by
  decide +kernel
def t54042 : CertTree := (.conflictDup 0 3 7 10)
theorem t54042_ok : checkTreeNode 11 72 9 [1,8,4,0,3,0,0,6,5,2] [] [] t54042 = true := by
  decide +kernel
def t54041 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t54041_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,0,6,5,2] [8] [] t54041 = true := by
  decide +kernel
def t54040 : CertTree := (.branch false t89777 [(1,t89778),(3,t89779),(5,t89780)])
theorem t54040_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,6,8,5,2] [] [] t54040 = true := by
  dsimp only [t54040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89777_ok,t89778_ok,t89779_ok,t89780_ok]
  decide +kernel
def t54039 : CertTree := (.branch false t89773 [(1,t89774),(3,t89775),(7,t89776)])
theorem t54039_ok : checkTreeNode 11 72 9 [1,0,4,0,3,8,6,0,5,2] [] [] t54039 = true := by
  dsimp only [t54039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89773_ok,t89774_ok,t89775_ok,t89776_ok]
  decide +kernel
def t54038 : CertTree := (.branch false t89769 [(1,t89770),(5,t89771),(7,t89772)])
theorem t54038_ok : checkTreeNode 11 72 9 [1,0,4,8,3,0,6,0,5,2] [] [] t54038 = true := by
  dsimp only [t54038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89769_ok,t89770_ok,t89771_ok,t89772_ok]
  decide +kernel
def t54037 : CertTree := (.advance 0 2 t89768)
theorem t54037_ok : checkTreeNode 11 72 9 [1,8,4,0,3,0,6,0,5,2] [] [] t54037 = true := by
  dsimp only [t54037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89768_ok]
  decide +kernel
def t54036 : CertTree := (.dual 10000 [(833,p 0x54a41c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t54036_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,6,0,5,2] [8] [] t54036 = true := by
  decide +kernel
def t54035 : CertTree := (.advance 4 6 t89767)
theorem t54035_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,0,8,5,2] [] [] t54035 = true := by
  dsimp only [t54035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89767_ok]
  decide +kernel
def t54034 : CertTree := (.advance 4 6 t89766)
theorem t54034_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,8,0,5,2] [] [] t54034 = true := by
  dsimp only [t54034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89766_ok]
  decide +kernel
def t54033 : CertTree := (.advance 4 6 t89765)
theorem t54033_ok : checkTreeNode 11 72 9 [1,0,4,8,3,6,0,0,5,2] [] [] t54033 = true := by
  dsimp only [t54033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89765_ok]
  decide +kernel
def t54032 : CertTree := (.conflictDup 0 2 4 6)
theorem t54032_ok : checkTreeNode 11 72 9 [1,8,4,0,3,6,0,0,5,2] [] [] t54032 = true := by
  decide +kernel
def t54031 : CertTree := (.dual 8 [(1,p 0x5531ce60e728b14830e1882),(1,p 0x54f1ce60e728b14830e1882)] [])
theorem t54031_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,0,0,5,2] [8] [] t54031 = true := by
  decide +kernel
def t54030 : CertTree := (.conflictDup 2 5 7 9)
theorem t54030_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,0,8,5,2] [] [] t54030 = true := by
  decide +kernel
def t54029 : CertTree := (.advance 3 5 t89764)
theorem t54029_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,8,0,5,2] [] [] t54029 = true := by
  dsimp only [t54029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89764_ok]
  decide +kernel
def t54028 : CertTree := (.advance 3 5 t89763)
theorem t54028_ok : checkTreeNode 11 72 9 [1,0,4,6,3,8,0,0,5,2] [] [] t54028 = true := by
  dsimp only [t54028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89763_ok]
  decide +kernel
def t54027 : CertTree := (.conflictDup 0 2 3 5)
theorem t54027_ok : checkTreeNode 11 72 9 [1,8,4,6,3,0,0,0,5,2] [] [] t54027 = true := by
  decide +kernel
def t54026 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t54026_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,0,0,5,2] [8] [] t54026 = true := by
  decide +kernel
def t54025 : CertTree := (.branch false t89759 [(1,t89760),(3,t89761),(5,t89762)])
theorem t54025_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,7,5,6,2] [] [] t54025 = true := by
  dsimp only [t54025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89759_ok,t89760_ok,t89761_ok,t89762_ok]
  decide +kernel
def t54024 : CertTree := (.branch false t89755 [(1,t89756),(3,t89757),(6,t89758)])
theorem t54024_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,0,5,6,2] [] [] t54024 = true := by
  dsimp only [t54024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89755_ok,t89756_ok,t89757_ok,t89758_ok]
  decide +kernel
def t54023 : CertTree := (.conflictDup 5 7 7 10)
theorem t54023_ok : checkTreeNode 11 72 9 [1,0,4,0,3,8,6,5,7,2] [] [] t54023 = true := by
  decide +kernel
def t54022 : CertTree := (.conflictDup 2 4 7 9)
theorem t54022_ok : checkTreeNode 11 72 9 [1,0,4,8,3,0,6,5,7,2] [] [] t54022 = true := by
  decide +kernel
def t54021 : CertTree := (.conflictDup 0 2 8 10)
theorem t54021_ok : checkTreeNode 11 72 9 [1,8,4,0,3,0,6,5,7,2] [] [] t54021 = true := by
  decide +kernel
def t54020 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54020_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,6,5,7,2] [8] [] t54020 = true := by
  decide +kernel
def t54019 : CertTree := (.conflictDup 4 6 8 10)
theorem t54019_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,6,5,8,2] [] [] t54019 = true := by
  decide +kernel
def t54018 : CertTree := (.conflictDup 3 5 6 8)
theorem t54018_ok : checkTreeNode 11 72 9 [1,0,4,8,3,7,6,5,0,2] [] [] t54018 = true := by
  decide +kernel
def t54017 : CertTree := (.conflictDup 0 3 5 7)
theorem t54017_ok : checkTreeNode 11 72 9 [1,8,4,0,3,7,6,5,0,2] [] [] t54017 = true := by
  decide +kernel
def t54016 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t54016_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,6,5,0,2] [8] [] t54016 = true := by
  decide +kernel
def t54015 : CertTree := (.conflictDup 5 7 7 9)
theorem t54015_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,7,5,8,2] [] [] t54015 = true := by
  decide +kernel
def t54014 : CertTree := (.conflictDup 2 4 6 8)
theorem t54014_ok : checkTreeNode 11 72 9 [1,0,4,8,3,6,7,5,0,2] [] [] t54014 = true := by
  decide +kernel
def t54013 : CertTree := (.conflictDup 1 3 6 8)
theorem t54013_ok : checkTreeNode 11 72 9 [1,8,4,0,3,6,7,5,0,2] [] [] t54013 = true := by
  decide +kernel
def t54012 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t54012_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,7,5,0,2] [8] [] t54012 = true := by
  decide +kernel
def t54011 : CertTree := (.advance 4 6 t89754)
theorem t54011_ok : checkTreeNode 11 72 9 [1,7,4,0,3,6,0,5,0,2] [] [] t54011 = true := by
  dsimp only [t54011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89754_ok]
  decide +kernel
def t54010 : CertTree := (.conflictDup 2 4 8 10)
theorem t54010_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,7,5,8,2] [] [] t54010 = true := by
  decide +kernel
def t54009 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t54009_ok : checkTreeNode 11 72 9 [1,0,4,6,3,8,7,5,0,2] [] [] t54009 = true := by
  decide +kernel
def t54008 : CertTree := (.conflictDup 1 3 6 8)
theorem t54008_ok : checkTreeNode 11 72 9 [1,8,4,6,3,0,7,5,0,2] [] [] t54008 = true := by
  decide +kernel
def t54007 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t54007_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,7,5,0,2] [8] [] t54007 = true := by
  decide +kernel
def t54006 : CertTree := (.conflictDup 1 3 8 10)
theorem t54006_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,0,5,8,2] [] [] t54006 = true := by
  decide +kernel
def t54005 : CertTree := (.branch false t89750 [(3,t89751),(5,t89752),(8,t89753)])
theorem t54005_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,8,5,0,2] [] [] t54005 = true := by
  dsimp only [t54005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89750_ok,t89751_ok,t89752_ok,t89753_ok]
  decide +kernel
def t54004 : CertTree := (.conflictDup 0 3 4 6)
theorem t54004_ok : checkTreeNode 11 72 9 [1,6,4,0,3,8,0,5,0,2] [] [] t54004 = true := by
  decide +kernel
def t54003 : CertTree := (.conflictDup 0 3 3 5)
theorem t54003_ok : checkTreeNode 11 72 9 [1,6,4,8,3,0,0,5,0,2] [] [] t54003 = true := by
  decide +kernel
def t54002 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t54002_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,0,5,0,2] [8] [] t54002 = true := by
  decide +kernel
def t54001 : CertTree := (.branch false t89746 [(1,t89747),(3,t89748),(5,t89749)])
theorem t54001_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,5,7,6,2] [] [] t54001 = true := by
  dsimp only [t54001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89746_ok,t89747_ok,t89748_ok,t89749_ok]
  decide +kernel
def t54000 : CertTree := (.branch false t89742 [(1,t89743),(3,t89744),(7,t89745)])
theorem t54000_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,5,0,6,2] [] [] t54000 = true := by
  dsimp only [t54000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89742_ok,t89743_ok,t89744_ok,t89745_ok]
  decide +kernel
def t53999 : CertTree := (.branch false t89738 [(1,t89739),(5,t89740),(7,t89741)])
theorem t53999_ok : checkTreeNode 11 72 9 [1,0,4,7,3,0,5,0,6,2] [] [] t53999 = true := by
  dsimp only [t53999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89738_ok,t89739_ok,t89740_ok,t89741_ok]
  decide +kernel
def t53998 : CertTree := (.conflictDup 5 7 7 9)
theorem t53998_ok : checkTreeNode 11 72 9 [1,0,4,0,3,8,5,6,7,2] [] [] t53998 = true := by
  decide +kernel
def t53997 : CertTree := (.conflictDup 2 5 7 10)
theorem t53997_ok : checkTreeNode 11 72 9 [1,0,4,8,3,0,5,6,7,2] [] [] t53997 = true := by
  decide +kernel
def t53996 : CertTree := (.conflictDup 0 2 8 10)
theorem t53996_ok : checkTreeNode 11 72 9 [1,8,4,0,3,0,5,6,7,2] [] [] t53996 = true := by
  decide +kernel
def t53995 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t53995_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,5,6,7,2] [8] [] t53995 = true := by
  decide +kernel
def t53994 : CertTree := (.conflictDup 4 6 8 10)
theorem t53994_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,5,6,8,2] [] [] t53994 = true := by
  decide +kernel
def t53993 : CertTree := (.conflictDup 3 5 6 8)
theorem t53993_ok : checkTreeNode 11 72 9 [1,0,4,8,3,7,5,6,0,2] [] [] t53993 = true := by
  decide +kernel
def t53992 : CertTree := (.conflictDup 1 3 5 7)
theorem t53992_ok : checkTreeNode 11 72 9 [1,8,4,0,3,7,5,6,0,2] [] [] t53992 = true := by
  decide +kernel
def t53991 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53991_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,5,6,0,2] [8] [] t53991 = true := by
  decide +kernel
def t53990 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t53990_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,5,7,8,2] [] [] t53990 = true := by
  decide +kernel
def t53989 : CertTree := (.conflictDup 2 4 6 8)
theorem t53989_ok : checkTreeNode 11 72 9 [1,0,4,8,3,6,5,7,0,2] [] [] t53989 = true := by
  decide +kernel
def t53988 : CertTree := (.conflictDup 1 3 6 8)
theorem t53988_ok : checkTreeNode 11 72 9 [1,8,4,0,3,6,5,7,0,2] [] [] t53988 = true := by
  decide +kernel
def t53987 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53987_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,5,7,0,2] [8] [] t53987 = true := by
  decide +kernel
def t53986 : CertTree := (.conflictDup 2 4 8 10)
theorem t53986_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,5,7,8,2] [] [] t53986 = true := by
  decide +kernel
def t53985 : CertTree := (.conflictDup 2 5 5 7)
theorem t53985_ok : checkTreeNode 11 72 9 [1,0,4,6,3,8,5,7,0,2] [] [] t53985 = true := by
  decide +kernel
def t53984 : CertTree := (.conflictDup 1 3 6 8)
theorem t53984_ok : checkTreeNode 11 72 9 [1,8,4,6,3,0,5,7,0,2] [] [] t53984 = true := by
  decide +kernel
def t53983 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t53983_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,5,7,0,2] [8] [] t53983 = true := by
  decide +kernel
def t53982 : CertTree := (.conflictDup 1 3 8 10)
theorem t53982_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,5,0,8,2] [] [] t53982 = true := by
  decide +kernel
def t53981 : CertTree := (.branch false t89734 [(3,t89735),(5,t89736),(8,t89737)])
theorem t53981_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,5,8,0,2] [] [] t53981 = true := by
  dsimp only [t53981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89734_ok,t89735_ok,t89736_ok,t89737_ok]
  decide +kernel
def t53980 : CertTree := (.conflictDup 0 3 4 6)
theorem t53980_ok : checkTreeNode 11 72 9 [1,6,4,0,3,8,5,0,0,2] [] [] t53980 = true := by
  decide +kernel
def t53979 : CertTree := (.conflictDup 0 3 3 5)
theorem t53979_ok : checkTreeNode 11 72 9 [1,6,4,8,3,0,5,0,0,2] [] [] t53979 = true := by
  decide +kernel
def t53978 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t53978_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,5,0,0,2] [8] [] t53978 = true := by
  decide +kernel
def t53977 : CertTree := (.advance 8 10 t89733)
theorem t53977_ok : checkTreeNode 11 72 9 [1,0,4,0,3,5,0,6,7,2] [] [] t53977 = true := by
  dsimp only [t53977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89733_ok]
  decide +kernel
def t53976 : CertTree := (.branch false t89729 [(1,t89730),(3,t89731),(8,t89732)])
theorem t53976_ok : checkTreeNode 11 72 9 [1,0,4,0,3,5,7,6,0,2] [] [] t53976 = true := by
  dsimp only [t53976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89729_ok,t89730_ok,t89731_ok,t89732_ok]
  decide +kernel
def t53975 : CertTree := (.advance 8 10 t89728)
theorem t53975_ok : checkTreeNode 11 72 9 [1,0,4,0,3,5,6,0,7,2] [] [] t53975 = true := by
  dsimp only [t53975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89728_ok]
  decide +kernel
def t53974 : CertTree := (.branch false t89724 [(1,t89725),(3,t89726),(8,t89727)])
theorem t53974_ok : checkTreeNode 11 72 9 [1,0,4,0,3,5,6,7,0,2] [] [] t53974 = true := by
  dsimp only [t53974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89724_ok,t89725_ok,t89726_ok,t89727_ok]
  decide +kernel
def t53973 : CertTree := (.branch false t89719 [(3,t89720),(6,t89721),(7,t89722),(8,t89723)])
theorem t53973_ok : checkTreeNode 11 72 9 [1,6,4,0,3,5,0,0,0,2] [] [] t53973 = true := by
  dsimp only [t53973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89719_ok,t89720_ok,t89721_ok,t89722_ok,t89723_ok]
  decide +kernel
def t27765 : CertTree := (.branch false t54041 [(1,t54042),(3,t54043),(5,t54044),(6,t54045)])
theorem t27765_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,0,6,5,2] [] [] t27765 = true := by
  dsimp only [t27765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54041_ok,t54042_ok,t54043_ok,t54044_ok,t54045_ok]
  decide +kernel
def t27764 : CertTree := (.branch false t54036 [(1,t54037),(3,t54038),(5,t54039),(7,t54040)])
theorem t27764_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,6,0,5,2] [] [] t27764 = true := by
  dsimp only [t27764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54036_ok,t54037_ok,t54038_ok,t54039_ok,t54040_ok]
  decide +kernel
def t27763 : CertTree := (.branch false t54031 [(1,t54032),(3,t54033),(6,t54034),(7,t54035)])
theorem t27763_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,0,0,5,2] [] [] t27763 = true := by
  dsimp only [t27763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54031_ok,t54032_ok,t54033_ok,t54034_ok,t54035_ok]
  decide +kernel
def t27762 : CertTree := (.branch false t54026 [(1,t54027),(5,t54028),(6,t54029),(7,t54030)])
theorem t27762_ok : checkTreeNode 11 72 8 [1,0,4,6,3,0,0,0,5,2] [] [] t27762 = true := by
  dsimp only [t27762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54026_ok,t54027_ok,t54028_ok,t54029_ok,t54030_ok]
  decide +kernel
def t27761 : CertTree := (.advance 8 10 t54025)
theorem t27761_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,7,5,6,2] [] [] t27761 = true := by
  dsimp only [t27761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54025_ok]
  decide +kernel
def t27760 : CertTree := (.advance 8 10 t54024)
theorem t27760_ok : checkTreeNode 11 72 8 [1,0,4,0,3,7,0,5,6,2] [] [] t27760 = true := by
  dsimp only [t27760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54024_ok]
  decide +kernel
def t27759 : CertTree := (.conflictDup 2 4 7 9)
theorem t27759_ok : checkTreeNode 11 72 8 [1,0,4,7,3,0,0,5,6,2] [] [] t27759 = true := by
  decide +kernel
def t27758 : CertTree := (.conflictDup 0 2 8 10)
theorem t27758_ok : checkTreeNode 11 72 8 [1,7,4,0,3,0,0,5,6,2] [] [] t27758 = true := by
  decide +kernel
def t27757 : CertTree := (.dual 8 [(1,p 0x2678e628b14830e1882),(1,p 0x1e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t27757_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,0,5,6,2] [7] [] t27757 = true := by
  decide +kernel
def t27756 : CertTree := (.branch false t54020 [(1,t54021),(3,t54022),(5,t54023)])
theorem t27756_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,6,5,7,2] [] [] t27756 = true := by
  dsimp only [t27756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54020_ok,t54021_ok,t54022_ok,t54023_ok]
  decide +kernel
def t27755 : CertTree := (.branch false t54016 [(1,t54017),(3,t54018),(8,t54019)])
theorem t27755_ok : checkTreeNode 11 72 8 [1,0,4,0,3,7,6,5,0,2] [] [] t27755 = true := by
  dsimp only [t27755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54016_ok,t54017_ok,t54018_ok,t54019_ok]
  decide +kernel
def t27754 : CertTree := (.conflictDup 2 4 6 8)
theorem t27754_ok : checkTreeNode 11 72 8 [1,0,4,7,3,0,6,5,0,2] [] [] t27754 = true := by
  decide +kernel
def t27753 : CertTree := (.conflictDup 1 3 6 8)
theorem t27753_ok : checkTreeNode 11 72 8 [1,7,4,0,3,0,6,5,0,2] [] [] t27753 = true := by
  decide +kernel
def t27752 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27752_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,6,5,0,2] [7] [] t27752 = true := by
  decide +kernel
def t27751 : CertTree := (.conflictDup 4 6 8 10)
theorem t27751_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,0,5,7,2] [] [] t27751 = true := by
  decide +kernel
def t27750 : CertTree := (.branch false t54012 [(1,t54013),(3,t54014),(8,t54015)])
theorem t27750_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,7,5,0,2] [] [] t27750 = true := by
  dsimp only [t27750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54012_ok,t54013_ok,t54014_ok,t54015_ok]
  decide +kernel
def t27749 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27749_ok : checkTreeNode 11 72 8 [1,0,4,7,3,6,0,5,0,2] [] [] t27749 = true := by
  decide +kernel
def t27748 : CertTree := (.advance 0 2 t54011)
theorem t27748_ok : checkTreeNode 11 72 8 [1,7,4,0,3,6,0,5,0,2] [] [] t27748 = true := by
  dsimp only [t27748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54011_ok]
  decide +kernel
def t27747 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27747_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,0,5,0,2] [7] [] t27747 = true := by
  decide +kernel
def t27746 : CertTree := (.conflictDup 3 5 8 10)
theorem t27746_ok : checkTreeNode 11 72 8 [1,0,4,6,3,0,0,5,7,2] [] [] t27746 = true := by
  decide +kernel
def t27745 : CertTree := (.branch false t54007 [(1,t54008),(5,t54009),(8,t54010)])
theorem t27745_ok : checkTreeNode 11 72 8 [1,0,4,6,3,0,7,5,0,2] [] [] t27745 = true := by
  dsimp only [t27745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54007_ok,t54008_ok,t54009_ok,t54010_ok]
  decide +kernel
def t27744 : CertTree := (.conflictDup 2 4 4 6)
theorem t27744_ok : checkTreeNode 11 72 8 [1,0,4,6,3,7,0,5,0,2] [] [] t27744 = true := by
  decide +kernel
def t27743 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t27743_ok : checkTreeNode 11 72 8 [1,7,4,6,3,0,0,5,0,2] [] [] t27743 = true := by
  decide +kernel
def t27742 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27742_ok : checkTreeNode 11 72 8 [1,0,4,6,3,0,0,5,0,2] [7] [] t27742 = true := by
  decide +kernel
def t27741 : CertTree := (.branch false t54002 [(3,t54003),(5,t54004),(6,t54005),(8,t54006)])
theorem t27741_ok : checkTreeNode 11 72 8 [1,6,4,0,3,0,0,5,0,2] [] [] t27741 = true := by
  dsimp only [t27741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54002_ok,t54003_ok,t54004_ok,t54005_ok,t54006_ok]
  decide +kernel
def t27740 : CertTree := (.advance 8 10 t54001)
theorem t27740_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,5,7,6,2] [] [] t27740 = true := by
  dsimp only [t27740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54001_ok]
  decide +kernel
def t27739 : CertTree := (.advance 8 10 t54000)
theorem t27739_ok : checkTreeNode 11 72 8 [1,0,4,0,3,7,5,0,6,2] [] [] t27739 = true := by
  dsimp only [t27739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54000_ok]
  decide +kernel
def t27738 : CertTree := (.advance 8 10 t53999)
theorem t27738_ok : checkTreeNode 11 72 8 [1,0,4,7,3,0,5,0,6,2] [] [] t27738 = true := by
  dsimp only [t27738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53999_ok]
  decide +kernel
def t27737 : CertTree := (.conflictDup 0 2 8 10)
theorem t27737_ok : checkTreeNode 11 72 8 [1,7,4,0,3,0,5,0,6,2] [] [] t27737 = true := by
  decide +kernel
def t27736 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d1483122082),(1,p 0x4c841c78e628b10830e1882)] [])
theorem t27736_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,5,0,6,2] [7] [] t27736 = true := by
  decide +kernel
def t27735 : CertTree := (.branch false t53995 [(1,t53996),(3,t53997),(5,t53998)])
theorem t27735_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,5,6,7,2] [] [] t27735 = true := by
  dsimp only [t27735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53995_ok,t53996_ok,t53997_ok,t53998_ok]
  decide +kernel
def t27734 : CertTree := (.branch false t53991 [(1,t53992),(3,t53993),(8,t53994)])
theorem t27734_ok : checkTreeNode 11 72 8 [1,0,4,0,3,7,5,6,0,2] [] [] t27734 = true := by
  dsimp only [t27734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53991_ok,t53992_ok,t53993_ok,t53994_ok]
  decide +kernel
def t27733 : CertTree := (.conflictDup 2 4 6 8)
theorem t27733_ok : checkTreeNode 11 72 8 [1,0,4,7,3,0,5,6,0,2] [] [] t27733 = true := by
  decide +kernel
def t27732 : CertTree := (.conflictDup 1 3 6 8)
theorem t27732_ok : checkTreeNode 11 72 8 [1,7,4,0,3,0,5,6,0,2] [] [] t27732 = true := by
  decide +kernel
def t27731 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27731_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,5,6,0,2] [7] [] t27731 = true := by
  decide +kernel
def t27730 : CertTree := (.conflictDup 4 6 8 10)
theorem t27730_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,5,0,7,2] [] [] t27730 = true := by
  decide +kernel
def t27729 : CertTree := (.branch false t53987 [(1,t53988),(3,t53989),(8,t53990)])
theorem t27729_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,5,7,0,2] [] [] t27729 = true := by
  dsimp only [t27729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53987_ok,t53988_ok,t53989_ok,t53990_ok]
  decide +kernel
def t27728 : CertTree := (.conflictDup 2 4 5 7)
theorem t27728_ok : checkTreeNode 11 72 8 [1,0,4,7,3,6,5,0,0,2] [] [] t27728 = true := by
  decide +kernel
def t27727 : CertTree := (.conflictDup 1 3 5 7)
theorem t27727_ok : checkTreeNode 11 72 8 [1,7,4,0,3,6,5,0,0,2] [] [] t27727 = true := by
  decide +kernel
def t27726 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27726_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,5,0,0,2] [7] [] t27726 = true := by
  decide +kernel
def t27725 : CertTree := (.conflictDup 3 5 8 10)
theorem t27725_ok : checkTreeNode 11 72 8 [1,0,4,6,3,0,5,0,7,2] [] [] t27725 = true := by
  decide +kernel
def t27724 : CertTree := (.branch false t53983 [(1,t53984),(5,t53985),(8,t53986)])
theorem t27724_ok : checkTreeNode 11 72 8 [1,0,4,6,3,0,5,7,0,2] [] [] t27724 = true := by
  dsimp only [t27724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53983_ok,t53984_ok,t53985_ok,t53986_ok]
  decide +kernel
def t27723 : CertTree := (.conflictDup 2 4 4 6)
theorem t27723_ok : checkTreeNode 11 72 8 [1,0,4,6,3,7,5,0,0,2] [] [] t27723 = true := by
  decide +kernel
def t27722 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t27722_ok : checkTreeNode 11 72 8 [1,7,4,6,3,0,5,0,0,2] [] [] t27722 = true := by
  decide +kernel
def t27721 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t27721_ok : checkTreeNode 11 72 8 [1,0,4,6,3,0,5,0,0,2] [7] [] t27721 = true := by
  decide +kernel
def t27720 : CertTree := (.branch false t53978 [(3,t53979),(5,t53980),(7,t53981),(8,t53982)])
theorem t27720_ok : checkTreeNode 11 72 8 [1,6,4,0,3,0,5,0,0,2] [] [] t27720 = true := by
  dsimp only [t27720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53978_ok,t53979_ok,t53980_ok,t53981_ok,t53982_ok]
  decide +kernel
def t27719 : CertTree := (.advance 4 6 t53977)
theorem t27719_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,0,6,7,2] [] [] t27719 = true := by
  dsimp only [t27719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53977_ok]
  decide +kernel
def t27718 : CertTree := (.advance 4 6 t53976)
theorem t27718_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,7,6,0,2] [] [] t27718 = true := by
  dsimp only [t27718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53976_ok]
  decide +kernel
def t27717 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27717_ok : checkTreeNode 11 72 8 [1,0,4,7,3,5,0,6,0,2] [] [] t27717 = true := by
  decide +kernel
def t27716 : CertTree := (.conflictDup 0 2 4 6)
theorem t27716_ok : checkTreeNode 11 72 8 [1,7,4,0,3,5,0,6,0,2] [] [] t27716 = true := by
  decide +kernel
def t27715 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27715_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,0,6,0,2] [7] [] t27715 = true := by
  decide +kernel
def t27714 : CertTree := (.advance 4 6 t53975)
theorem t27714_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,6,0,7,2] [] [] t27714 = true := by
  dsimp only [t27714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53975_ok]
  decide +kernel
def t27713 : CertTree := (.advance 4 6 t53974)
theorem t27713_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,6,7,0,2] [] [] t27713 = true := by
  dsimp only [t27713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53974_ok]
  decide +kernel
def t27712 : CertTree := (.conflictDup 2 4 5 7)
theorem t27712_ok : checkTreeNode 11 72 8 [1,0,4,7,3,5,6,0,0,2] [] [] t27712 = true := by
  decide +kernel
def t27711 : CertTree := (.conflictDup 1 3 5 7)
theorem t27711_ok : checkTreeNode 11 72 8 [1,7,4,0,3,5,6,0,0,2] [] [] t27711 = true := by
  decide +kernel
def t27710 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27710_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,6,0,0,2] [7] [] t27710 = true := by
  decide +kernel
def t27709 : CertTree := (.advance 4 6 t53973)
theorem t27709_ok : checkTreeNode 11 72 8 [1,6,4,0,3,5,0,0,0,2] [] [] t27709 = true := by
  dsimp only [t27709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53973_ok]
  decide +kernel
def t27708 : CertTree := (.conflictDup 2 4 8 10)
theorem t27708_ok : checkTreeNode 11 72 8 [1,0,4,5,3,0,0,6,7,2] [] [] t27708 = true := by
  decide +kernel
def t27707 : CertTree := (.dual 16 [(1,p 0x54a4a0524e448314398818c3162882),(1,p 0x54a4a0524e447314318818c3162882),(4,p 0x4a52)] [])
theorem t27707_ok : checkTreeNode 11 72 8 [1,0,4,5,3,0,7,6,0,2] [] [] t27707 = true := by
  decide +kernel
def t27706 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27706_ok : checkTreeNode 11 72 8 [1,0,4,5,3,7,0,6,0,2] [] [] t27706 = true := by
  decide +kernel
def t27705 : CertTree := (.conflictDup 0 2 3 5)
theorem t27705_ok : checkTreeNode 11 72 8 [1,7,4,5,3,0,0,6,0,2] [] [] t27705 = true := by
  decide +kernel
def t27704 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t27704_ok : checkTreeNode 11 72 8 [1,0,4,5,3,0,0,6,0,2] [7] [] t27704 = true := by
  decide +kernel
def t11459 : CertTree := (.advance 8 10 t27765)
theorem t11459_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,6,5,2] [] [] t11459 = true := by
  dsimp only [t11459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27765_ok]
  decide +kernel
def t11458 : CertTree := (.advance 8 10 t27764)
theorem t11458_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,6,0,5,2] [] [] t11458 = true := by
  dsimp only [t11458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27764_ok]
  decide +kernel
def t11457 : CertTree := (.advance 8 10 t27763)
theorem t11457_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,0,0,5,2] [] [] t11457 = true := by
  dsimp only [t11457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27763_ok]
  decide +kernel
def t11456 : CertTree := (.advance 8 10 t27762)
theorem t11456_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,0,0,5,2] [] [] t11456 = true := by
  dsimp only [t11456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27762_ok]
  decide +kernel
def t11455 : CertTree := (.conflictDup 0 2 8 10)
theorem t11455_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,0,0,5,2] [] [] t11455 = true := by
  decide +kernel
def t11454 : CertTree := (.dual 10000 [(606,p 0xaaa88e628d1483122082),(303,p 0xaaa88e628b14830e1882),(1061,p 0xa9e78e628b14830e1882),(151,p 0x2a79e318a14840e1882),(152,p 0xf18c60a1082)] [])
theorem t11454_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,0,5,2] [6] [] t11454 = true := by
  decide +kernel
def t11453 : CertTree := (.branch false t27757 [(1,t27758),(3,t27759),(5,t27760),(6,t27761)])
theorem t11453_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,5,6,2] [] [] t11453 = true := by
  dsimp only [t11453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27757_ok,t27758_ok,t27759_ok,t27760_ok,t27761_ok]
  decide +kernel
def t11452 : CertTree := (.branch false t27752 [(1,t27753),(3,t27754),(5,t27755),(8,t27756)])
theorem t11452_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,6,5,0,2] [] [] t11452 = true := by
  dsimp only [t11452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27752_ok,t27753_ok,t27754_ok,t27755_ok,t27756_ok]
  decide +kernel
def t11451 : CertTree := (.branch false t27747 [(1,t27748),(3,t27749),(6,t27750),(8,t27751)])
theorem t11451_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,0,5,0,2] [] [] t11451 = true := by
  dsimp only [t11451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27747_ok,t27748_ok,t27749_ok,t27750_ok,t27751_ok]
  decide +kernel
def t11450 : CertTree := (.branch false t27742 [(1,t27743),(5,t27744),(6,t27745),(8,t27746)])
theorem t11450_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,0,5,0,2] [] [] t11450 = true := by
  dsimp only [t11450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27742_ok,t27743_ok,t27744_ok,t27745_ok,t27746_ok]
  decide +kernel
def t11449 : CertTree := (.advance 0 2 t27741)
theorem t11449_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,0,5,0,2] [] [] t11449 = true := by
  dsimp only [t11449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27741_ok]
  decide +kernel
def t11448 : CertTree := (.dual 16 [(2,p 0x1529282a88e628d1483122082),(1,p 0x54a4a079e318a14840e1882)] [])
theorem t11448_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,5,0,2] [6] [] t11448 = true := by
  decide +kernel
def t11447 : CertTree := (.branch false t27736 [(1,t27737),(3,t27738),(5,t27739),(7,t27740)])
theorem t11447_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,5,0,6,2] [] [] t11447 = true := by
  dsimp only [t11447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27736_ok,t27737_ok,t27738_ok,t27739_ok,t27740_ok]
  decide +kernel
def t11446 : CertTree := (.branch false t27731 [(1,t27732),(3,t27733),(5,t27734),(8,t27735)])
theorem t11446_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,5,6,0,2] [] [] t11446 = true := by
  dsimp only [t11446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27731_ok,t27732_ok,t27733_ok,t27734_ok,t27735_ok]
  decide +kernel
def t11445 : CertTree := (.branch false t27726 [(1,t27727),(3,t27728),(7,t27729),(8,t27730)])
theorem t11445_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,5,0,0,2] [] [] t11445 = true := by
  dsimp only [t11445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27726_ok,t27727_ok,t27728_ok,t27729_ok,t27730_ok]
  decide +kernel
def t11444 : CertTree := (.branch false t27721 [(1,t27722),(5,t27723),(7,t27724),(8,t27725)])
theorem t11444_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,5,0,0,2] [] [] t11444 = true := by
  dsimp only [t11444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27721_ok,t27722_ok,t27723_ok,t27724_ok,t27725_ok]
  decide +kernel
def t11443 : CertTree := (.advance 0 2 t27720)
theorem t11443_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,5,0,0,2] [] [] t11443 = true := by
  dsimp only [t11443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27720_ok]
  decide +kernel
def t11442 : CertTree := (.dual 5001 [(682,p 0x1554a41c88e628d1483122082),(227,p 0x1521081e398a10840e1882)] [])
theorem t11442_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,5,0,0,2] [6] [] t11442 = true := by
  decide +kernel
def t11441 : CertTree := (.conflictDup 4 6 8 10)
theorem t11441_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,0,6,2] [] [] t11441 = true := by
  decide +kernel
def t11440 : CertTree := (.branch false t27715 [(1,t27716),(3,t27717),(6,t27718),(8,t27719)])
theorem t11440_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,6,0,2] [] [] t11440 = true := by
  dsimp only [t11440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27715_ok,t27716_ok,t27717_ok,t27718_ok,t27719_ok]
  decide +kernel
def t11439 : CertTree := (.branch false t27710 [(1,t27711),(3,t27712),(7,t27713),(8,t27714)])
theorem t11439_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,6,0,0,2] [] [] t11439 = true := by
  dsimp only [t11439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27710_ok,t27711_ok,t27712_ok,t27713_ok,t27714_ok]
  decide +kernel
def t11438 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11438_ok : checkTreeNode 11 72 7 [1,0,4,6,3,5,0,0,0,2] [] [] t11438 = true := by
  decide +kernel
def t11437 : CertTree := (.advance 0 2 t27709)
theorem t11437_ok : checkTreeNode 11 72 7 [1,6,4,0,3,5,0,0,0,2] [] [] t11437 = true := by
  dsimp only [t11437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27709_ok]
  decide +kernel
def t11436 : CertTree := (.dual 10000 [(714,p 0x1555528e614728f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t11436_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,0,0,2] [6] [] t11436 = true := by
  decide +kernel
def t11435 : CertTree := (.conflictDup 3 5 8 10)
theorem t11435_ok : checkTreeNode 11 72 7 [1,0,4,5,3,0,0,0,6,2] [] [] t11435 = true := by
  decide +kernel
def t11434 : CertTree := (.branch false t27704 [(1,t27705),(5,t27706),(6,t27707),(8,t27708)])
theorem t11434_ok : checkTreeNode 11 72 7 [1,0,4,5,3,0,0,6,0,2] [] [] t11434 = true := by
  dsimp only [t11434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27704_ok,t27705_ok,t27706_ok,t27707_ok,t27708_ok]
  decide +kernel
def t11433 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t11433_ok : checkTreeNode 11 72 7 [1,0,4,5,3,0,6,0,0,2] [] [] t11433 = true := by
  decide +kernel
def t11432 : CertTree := (.conflictDup 2 4 4 6)
theorem t11432_ok : checkTreeNode 11 72 7 [1,0,4,5,3,6,0,0,0,2] [] [] t11432 = true := by
  decide +kernel
def t11431 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t11431_ok : checkTreeNode 11 72 7 [1,6,4,5,3,0,0,0,0,2] [] [] t11431 = true := by
  decide +kernel
def t11430 : CertTree := (.dual 30 [(1,p 0x15555548314398818c3162882),(2,p 0xaaaaa2398a18c4122082),(2,p 0x5553cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t11430_ok : checkTreeNode 11 72 7 [1,0,4,5,3,0,0,0,0,2] [6] [] t11430 = true := by
  decide +kernel
def t3632 : CertTree := (.dual 8 [(1,p 0x2aaaa88e62863105922082),(1,p 0x1544f34631438a1082)] [])
theorem t3632_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,0,0,2] [5] [] t3632 = true := by
  decide +kernel
def t3631 : CertTree := (.branch false t11454 [(1,t11455),(3,t11456),(5,t11457),(6,t11458),(7,t11459)])
theorem t3631_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,0,5,2] [] [] t3631 = true := by
  dsimp only [t3631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11454_ok,t11455_ok,t11456_ok,t11457_ok,t11458_ok,t11459_ok]
  decide +kernel
def t3630 : CertTree := (.branch false t11448 [(1,t11449),(3,t11450),(5,t11451),(6,t11452),(8,t11453)])
theorem t3630_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,5,0,2] [] [] t3630 = true := by
  dsimp only [t3630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11448_ok,t11449_ok,t11450_ok,t11451_ok,t11452_ok,t11453_ok]
  decide +kernel
def t3629 : CertTree := (.branch false t11442 [(1,t11443),(3,t11444),(5,t11445),(7,t11446),(8,t11447)])
theorem t3629_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,5,0,0,2] [] [] t3629 = true := by
  dsimp only [t3629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11442_ok,t11443_ok,t11444_ok,t11445_ok,t11446_ok,t11447_ok]
  decide +kernel
def t3628 : CertTree := (.branch false t11436 [(1,t11437),(3,t11438),(6,t11439),(7,t11440),(8,t11441)])
theorem t3628_ok : checkTreeNode 11 72 6 [1,0,4,0,3,5,0,0,0,2] [] [] t3628 = true := by
  dsimp only [t3628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11436_ok,t11437_ok,t11438_ok,t11439_ok,t11440_ok,t11441_ok]
  decide +kernel
def t3627 : CertTree := (.branch false t11430 [(1,t11431),(5,t11432),(6,t11433),(7,t11434),(8,t11435)])
theorem t3627_ok : checkTreeNode 11 72 6 [1,0,4,5,3,0,0,0,0,2] [] [] t3627 = true := by
  dsimp only [t3627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11430_ok,t11431_ok,t11432_ok,t11433_ok,t11434_ok,t11435_ok]
  decide +kernel
end Pure11L72
