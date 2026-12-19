import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211012 : CertTree := (.conflictDup 2 4 8 11)
theorem t211012_ok : checkTreeNode 12 85 18 [1,9,3,17,5,11,8,7,14,4,2] [] [] t211012 = true := by
  decide +kernel
def t211011 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211011_ok : checkTreeNode 12 85 18 [1,9,3,0,5,11,8,7,14,4,2] [17] [] t211011 = true := by
  decide +kernel
def t210543 : CertTree := (.branch false t211011 [(3,t211012)])
theorem t210543_ok : checkTreeNode 12 85 17 [1,9,3,0,5,11,8,7,14,4,2] [] [] t210543 = true := by
  dsimp only [t210543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211011_ok,t211012_ok]
  decide +kernel
def t210542 : CertTree := (.conflictDup 4 7 8 10)
theorem t210542_ok : checkTreeNode 12 85 17 [1,10,3,0,5,7,8,9,16,4,2] [] [] t210542 = true := by
  decide +kernel
def t210541 : CertTree := (.conflictDup 2 5 5 8)
theorem t210541_ok : checkTreeNode 12 85 17 [1,10,3,16,5,7,8,9,0,4,2] [] [] t210541 = true := by
  decide +kernel
def t210540 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210540_ok : checkTreeNode 12 85 17 [1,10,3,0,5,7,8,9,0,4,2] [16] [] t210540 = true := by
  decide +kernel
def t209177 : CertTree := (.advance 4 6 t210543)
theorem t209177_ok : checkTreeNode 12 85 16 [1,9,3,0,5,11,8,7,14,4,2] [] [] t209177 = true := by
  dsimp only [t209177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210543_ok]
  decide +kernel
def t209176 : CertTree := (.conflictDup 4 7 8 11)
theorem t209176_ok : checkTreeNode 12 85 16 [1,10,3,0,5,7,9,8,15,4,2] [] [] t209176 = true := by
  decide +kernel
def t209175 : CertTree := (.conflictDup 0 4 4 8)
theorem t209175_ok : checkTreeNode 12 85 16 [1,10,3,15,5,7,9,8,0,4,2] [] [] t209175 = true := by
  decide +kernel
def t209174 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209174_ok : checkTreeNode 12 85 16 [1,10,3,0,5,7,9,8,0,4,2] [15] [] t209174 = true := by
  decide +kernel
def t209173 : CertTree := (.branch false t210540 [(3,t210541),(8,t210542)])
theorem t209173_ok : checkTreeNode 12 85 16 [1,10,3,0,5,7,8,9,0,4,2] [] [] t209173 = true := by
  dsimp only [t209173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210540_ok,t210541_ok,t210542_ok]
  decide +kernel
def t204826 : CertTree := (.advance 6 8 t209177)
theorem t204826_ok : checkTreeNode 12 85 15 [1,9,3,0,5,11,8,7,14,4,2] [] [] t204826 = true := by
  dsimp only [t204826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209177_ok]
  decide +kernel
def t204825 : CertTree := (.conflictDup 1 4 5 8)
theorem t204825_ok : checkTreeNode 12 85 15 [1,9,3,14,5,11,8,7,0,4,2] [] [] t204825 = true := by
  decide +kernel
def t204824 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204824_ok : checkTreeNode 12 85 15 [1,9,3,0,5,11,8,7,0,4,2] [14] [] t204824 = true := by
  decide +kernel
def t204823 : CertTree := (.conflictDup 4 6 8 10)
theorem t204823_ok : checkTreeNode 12 85 15 [1,8,3,0,5,13,10,7,14,4,2] [] [] t204823 = true := by
  decide +kernel
def t204822 : CertTree := (.conflictDup 2 4 6 8)
theorem t204822_ok : checkTreeNode 12 85 15 [1,8,3,14,5,13,10,7,0,4,2] [] [] t204822 = true := by
  decide +kernel
def t204821 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204821_ok : checkTreeNode 12 85 15 [1,8,3,0,5,13,10,7,0,4,2] [14] [] t204821 = true := by
  decide +kernel
def t204820 : CertTree := (.conflictDup 3 5 8 10)
theorem t204820_ok : checkTreeNode 12 85 15 [1,8,3,13,5,0,10,7,14,4,2] [] [] t204820 = true := by
  decide +kernel
def t204819 : CertTree := (.conflictDup 1 4 5 7)
theorem t204819_ok : checkTreeNode 12 85 15 [1,8,3,13,5,14,10,7,0,4,2] [] [] t204819 = true := by
  decide +kernel
def t204818 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204818_ok : checkTreeNode 12 85 15 [1,8,3,13,5,0,10,7,0,4,2] [14] [] t204818 = true := by
  decide +kernel
def t204817 : CertTree := (.conflictDup 5 7 7 10)
theorem t204817_ok : checkTreeNode 12 85 15 [1,8,3,0,5,10,14,7,13,4,2] [] [] t204817 = true := by
  decide +kernel
def t204816 : CertTree := (.conflictDup 3 5 8 11)
theorem t204816_ok : checkTreeNode 12 85 15 [1,8,3,14,5,10,0,7,13,4,2] [] [] t204816 = true := by
  decide +kernel
def t204815 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204815_ok : checkTreeNode 12 85 15 [1,8,3,0,5,10,0,7,13,4,2] [14] [] t204815 = true := by
  decide +kernel
def t204814 : CertTree := (.conflictDup 6 8 8 11)
theorem t204814_ok : checkTreeNode 12 85 15 [1,8,3,0,5,10,13,7,14,4,2] [] [] t204814 = true := by
  decide +kernel
def t204813 : CertTree := (.conflictDup 1 5 5 8)
theorem t204813_ok : checkTreeNode 12 85 15 [1,8,3,14,5,10,13,7,0,4,2] [] [] t204813 = true := by
  decide +kernel
def t204812 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204812_ok : checkTreeNode 12 85 15 [1,8,3,0,5,10,13,7,0,4,2] [14] [] t204812 = true := by
  decide +kernel
def t204811 : CertTree := (.conflictDup 5 7 8 10)
theorem t204811_ok : checkTreeNode 12 85 15 [1,9,3,0,5,11,7,8,14,4,2] [] [] t204811 = true := by
  decide +kernel
def t204810 : CertTree := (.conflictDup 1 4 5 8)
theorem t204810_ok : checkTreeNode 12 85 15 [1,9,3,14,5,11,7,8,0,4,2] [] [] t204810 = true := by
  decide +kernel
def t204809 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204809_ok : checkTreeNode 12 85 15 [1,9,3,0,5,11,7,8,0,4,2] [14] [] t204809 = true := by
  decide +kernel
def t204808 : CertTree := (.conflictDup 5 7 8 11)
theorem t204808_ok : checkTreeNode 12 85 15 [1,8,3,0,5,13,7,10,14,4,2] [] [] t204808 = true := by
  decide +kernel
def t204807 : CertTree := (.conflictDup 2 4 6 8)
theorem t204807_ok : checkTreeNode 12 85 15 [1,8,3,14,5,13,7,10,0,4,2] [] [] t204807 = true := by
  decide +kernel
def t204806 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204806_ok : checkTreeNode 12 85 15 [1,8,3,0,5,13,7,10,0,4,2] [14] [] t204806 = true := by
  decide +kernel
def t204805 : CertTree := (.conflictDup 3 5 8 10)
theorem t204805_ok : checkTreeNode 12 85 15 [1,8,3,13,5,0,7,10,14,4,2] [] [] t204805 = true := by
  decide +kernel
def t204804 : CertTree := (.conflictDup 2 5 5 7)
theorem t204804_ok : checkTreeNode 12 85 15 [1,8,3,13,5,14,7,10,0,4,2] [] [] t204804 = true := by
  decide +kernel
def t204803 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204803_ok : checkTreeNode 12 85 15 [1,8,3,13,5,0,7,10,0,4,2] [14] [] t204803 = true := by
  decide +kernel
def t204802 : CertTree := (.conflictDup 6 8 8 11)
theorem t204802_ok : checkTreeNode 12 85 15 [1,8,3,0,5,10,7,13,14,4,2] [] [] t204802 = true := by
  decide +kernel
def t204801 : CertTree := (.conflictDup 1 5 5 8)
theorem t204801_ok : checkTreeNode 12 85 15 [1,8,3,14,5,10,7,13,0,4,2] [] [] t204801 = true := by
  decide +kernel
def t204800 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204800_ok : checkTreeNode 12 85 15 [1,8,3,0,5,10,7,13,0,4,2] [14] [] t204800 = true := by
  decide +kernel
def t204799 : CertTree := (.branch false t209174 [(3,t209175),(8,t209176)])
theorem t204799_ok : checkTreeNode 12 85 15 [1,10,3,0,5,7,9,8,0,4,2] [] [] t204799 = true := by
  dsimp only [t204799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209174_ok,t209175_ok,t209176_ok]
  decide +kernel
def t204798 : CertTree := (.advance 5 7 t209173)
theorem t204798_ok : checkTreeNode 12 85 15 [1,10,3,0,5,7,8,9,0,4,2] [] [] t204798 = true := by
  dsimp only [t204798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209173_ok]
  decide +kernel
def t193750 : CertTree := (.branch false t204824 [(3,t204825),(8,t204826)])
theorem t193750_ok : checkTreeNode 12 85 14 [1,9,3,0,5,11,8,7,0,4,2] [] [] t193750 = true := by
  dsimp only [t193750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204824_ok,t204825_ok,t204826_ok]
  decide +kernel
def t193749 : CertTree := (.conflictDup 6 8 8 10)
theorem t193749_ok : checkTreeNode 12 85 14 [1,8,3,0,5,0,10,7,13,4,2] [] [] t193749 = true := by
  decide +kernel
def t193748 : CertTree := (.branch false t204821 [(3,t204822),(8,t204823)])
theorem t193748_ok : checkTreeNode 12 85 14 [1,8,3,0,5,13,10,7,0,4,2] [] [] t193748 = true := by
  dsimp only [t193748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204821_ok,t204822_ok,t204823_ok]
  decide +kernel
def t193747 : CertTree := (.branch false t204818 [(5,t204819),(8,t204820)])
theorem t193747_ok : checkTreeNode 12 85 14 [1,8,3,13,5,0,10,7,0,4,2] [] [] t193747 = true := by
  dsimp only [t193747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204818_ok,t204819_ok,t204820_ok]
  decide +kernel
def t193746 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t193746_ok : checkTreeNode 12 85 14 [1,8,3,0,5,0,10,7,0,4,2] [13] [] t193746 = true := by
  decide +kernel
def t193745 : CertTree := (.branch false t204815 [(3,t204816),(6,t204817)])
theorem t193745_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,0,7,13,4,2] [] [] t193745 = true := by
  dsimp only [t193745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204815_ok,t204816_ok,t204817_ok]
  decide +kernel
def t193744 : CertTree := (.branch false t204812 [(3,t204813),(8,t204814)])
theorem t193744_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,13,7,0,4,2] [] [] t193744 = true := by
  dsimp only [t193744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204812_ok,t204813_ok,t204814_ok]
  decide +kernel
def t193743 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t193743_ok : checkTreeNode 12 85 14 [1,8,3,13,5,10,0,7,0,4,2] [] [] t193743 = true := by
  decide +kernel
def t193742 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193742_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,0,7,0,4,2] [13] [] t193742 = true := by
  decide +kernel
def t193741 : CertTree := (.branch false t204809 [(3,t204810),(8,t204811)])
theorem t193741_ok : checkTreeNode 12 85 14 [1,9,3,0,5,11,7,8,0,4,2] [] [] t193741 = true := by
  dsimp only [t193741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204809_ok,t204810_ok,t204811_ok]
  decide +kernel
def t193740 : CertTree := (.conflictDup 6 8 8 10)
theorem t193740_ok : checkTreeNode 12 85 14 [1,8,3,0,5,0,7,10,13,4,2] [] [] t193740 = true := by
  decide +kernel
def t193739 : CertTree := (.branch false t204806 [(3,t204807),(8,t204808)])
theorem t193739_ok : checkTreeNode 12 85 14 [1,8,3,0,5,13,7,10,0,4,2] [] [] t193739 = true := by
  dsimp only [t193739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204806_ok,t204807_ok,t204808_ok]
  decide +kernel
def t193738 : CertTree := (.branch false t204803 [(5,t204804),(8,t204805)])
theorem t193738_ok : checkTreeNode 12 85 14 [1,8,3,13,5,0,7,10,0,4,2] [] [] t193738 = true := by
  dsimp only [t193738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204803_ok,t204804_ok,t204805_ok]
  decide +kernel
def t193737 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t193737_ok : checkTreeNode 12 85 14 [1,8,3,0,5,0,7,10,0,4,2] [13] [] t193737 = true := by
  decide +kernel
def t193736 : CertTree := (.conflictDup 5 7 8 10)
theorem t193736_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,7,0,13,4,2] [] [] t193736 = true := by
  decide +kernel
def t193735 : CertTree := (.branch false t204800 [(3,t204801),(8,t204802)])
theorem t193735_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,7,13,0,4,2] [] [] t193735 = true := by
  dsimp only [t193735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204800_ok,t204801_ok,t204802_ok]
  decide +kernel
def t193734 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t193734_ok : checkTreeNode 12 85 14 [1,8,3,13,5,10,7,0,0,4,2] [] [] t193734 = true := by
  decide +kernel
def t193733 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t193733_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,7,0,0,4,2] [13] [] t193733 = true := by
  decide +kernel
def t193732 : CertTree := (.advance 0 3 t204799)
theorem t193732_ok : checkTreeNode 12 85 14 [1,10,3,0,5,7,9,8,0,4,2] [] [] t193732 = true := by
  dsimp only [t193732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204799_ok]
  decide +kernel
def t193731 : CertTree := (.advance 0 3 t204798)
theorem t193731_ok : checkTreeNode 12 85 14 [1,10,3,0,5,7,8,9,0,4,2] [] [] t193731 = true := by
  dsimp only [t193731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204798_ok]
  decide +kernel
def t171676 : CertTree := (.advance 0 3 t193750)
theorem t171676_ok : checkTreeNode 12 85 13 [1,9,3,0,5,11,8,7,0,4,2] [] [] t171676 = true := by
  dsimp only [t171676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193750_ok]
  decide +kernel
def t171675 : CertTree := (.branch false t193746 [(3,t193747),(5,t193748),(8,t193749)])
theorem t171675_ok : checkTreeNode 12 85 13 [1,8,3,0,5,0,10,7,0,4,2] [] [] t171675 = true := by
  dsimp only [t171675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193746_ok,t193747_ok,t193748_ok,t193749_ok]
  decide +kernel
def t171674 : CertTree := (.branch false t193742 [(3,t193743),(6,t193744),(8,t193745)])
theorem t171674_ok : checkTreeNode 12 85 13 [1,8,3,0,5,10,0,7,0,4,2] [] [] t171674 = true := by
  dsimp only [t171674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193742_ok,t193743_ok,t193744_ok,t193745_ok]
  decide +kernel
def t171673 : CertTree := (.advance 0 3 t193741)
theorem t171673_ok : checkTreeNode 12 85 13 [1,9,3,0,5,11,7,8,0,4,2] [] [] t171673 = true := by
  dsimp only [t171673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193741_ok]
  decide +kernel
def t171672 : CertTree := (.branch false t193737 [(3,t193738),(5,t193739),(8,t193740)])
theorem t171672_ok : checkTreeNode 12 85 13 [1,8,3,0,5,0,7,10,0,4,2] [] [] t171672 = true := by
  dsimp only [t171672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193737_ok,t193738_ok,t193739_ok,t193740_ok]
  decide +kernel
def t171671 : CertTree := (.branch false t193733 [(3,t193734),(7,t193735),(8,t193736)])
theorem t171671_ok : checkTreeNode 12 85 13 [1,8,3,0,5,10,7,0,0,4,2] [] [] t171671 = true := by
  dsimp only [t171671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193733_ok,t193734_ok,t193735_ok,t193736_ok]
  decide +kernel
def t171670 : CertTree := (.advance 1 3 t193732)
theorem t171670_ok : checkTreeNode 12 85 13 [1,10,3,0,5,7,9,8,0,4,2] [] [] t171670 = true := by
  dsimp only [t171670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193732_ok]
  decide +kernel
def t171669 : CertTree := (.advance 1 3 t193731)
theorem t171669_ok : checkTreeNode 12 85 13 [1,10,3,0,5,7,8,9,0,4,2] [] [] t171669 = true := by
  dsimp only [t171669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193731_ok]
  decide +kernel
def t136925 : CertTree := (.conflictDup 6 8 8 10)
theorem t136925_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,8,7,11,4,2] [] [] t136925 = true := by
  decide +kernel
def t136924 : CertTree := (.advance 1 3 t171676)
theorem t136924_ok : checkTreeNode 12 85 12 [1,9,3,0,5,11,8,7,0,4,2] [] [] t136924 = true := by
  dsimp only [t136924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171676_ok]
  decide +kernel
def t136923 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e4473143188),(2,p 0x318c)] [])
theorem t136923_ok : checkTreeNode 12 85 12 [1,9,3,11,5,0,8,7,0,4,2] [] [] t136923 = true := by
  decide +kernel
def t136922 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t136922_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,8,7,0,4,2] [11] [] t136922 = true := by
  decide +kernel
def t136921 : CertTree := (.advance 0 3 t171675)
theorem t136921_ok : checkTreeNode 12 85 12 [1,8,3,0,5,0,10,7,0,4,2] [] [] t136921 = true := by
  dsimp only [t136921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171675_ok]
  decide +kernel
def t136920 : CertTree := (.advance 0 3 t171674)
theorem t136920_ok : checkTreeNode 12 85 12 [1,8,3,0,5,10,0,7,0,4,2] [] [] t136920 = true := by
  dsimp only [t136920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171674_ok]
  decide +kernel
def t136919 : CertTree := (.conflictDup 6 8 8 10)
theorem t136919_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,7,8,11,4,2] [] [] t136919 = true := by
  decide +kernel
def t136918 : CertTree := (.advance 1 3 t171673)
theorem t136918_ok : checkTreeNode 12 85 12 [1,9,3,0,5,11,7,8,0,4,2] [] [] t136918 = true := by
  dsimp only [t136918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171673_ok]
  decide +kernel
def t136917 : CertTree := (.dual 10003 [(1429,p 0x5cb4a04a4e4473143188),(1428,p 0x318c)] [])
theorem t136917_ok : checkTreeNode 12 85 12 [1,9,3,11,5,0,7,8,0,4,2] [] [] t136917 = true := by
  decide +kernel
def t136916 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t136916_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,7,8,0,4,2] [11] [] t136916 = true := by
  decide +kernel
def t136915 : CertTree := (.advance 0 3 t171672)
theorem t136915_ok : checkTreeNode 12 85 12 [1,8,3,0,5,0,7,10,0,4,2] [] [] t136915 = true := by
  dsimp only [t136915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171672_ok]
  decide +kernel
def t136914 : CertTree := (.advance 0 3 t171671)
theorem t136914_ok : checkTreeNode 12 85 12 [1,8,3,0,5,10,7,0,0,4,2] [] [] t136914 = true := by
  dsimp only [t136914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171671_ok]
  decide +kernel
def t136913 : CertTree := (.advance 4 6 t171670)
theorem t136913_ok : checkTreeNode 12 85 12 [1,10,3,0,5,7,9,8,0,4,2] [] [] t136913 = true := by
  dsimp only [t136913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171670_ok]
  decide +kernel
def t136912 : CertTree := (.advance 4 6 t171669)
theorem t136912_ok : checkTreeNode 12 85 12 [1,10,3,0,5,7,8,9,0,4,2] [] [] t136912 = true := by
  dsimp only [t136912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171669_ok]
  decide +kernel
def t98338 : CertTree := (.conflictDup 5 7 7 9)
theorem t98338_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,8,10,7,4,2] [] [] t98338 = true := by
  decide +kernel
def t98337 : CertTree := (.conflictDup 2 4 8 11)
theorem t98337_ok : checkTreeNode 12 85 11 [1,0,3,10,5,9,8,0,7,4,2] [] [] t98337 = true := by
  decide +kernel
def t98336 : CertTree := (.conflictDup 1 3 8 11)
theorem t98336_ok : checkTreeNode 12 85 11 [1,10,3,0,5,9,8,0,7,4,2] [] [] t98336 = true := by
  decide +kernel
def t98335 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t98335_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,8,0,7,4,2] [10] [] t98335 = true := by
  decide +kernel
def t98334 : CertTree := (.conflictDup 4 6 8 10)
theorem t98334_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,8,7,10,4,2] [] [] t98334 = true := by
  decide +kernel
def t98333 : CertTree := (.conflictDup 3 5 6 8)
theorem t98333_ok : checkTreeNode 12 85 11 [1,0,3,10,5,9,8,7,0,4,2] [] [] t98333 = true := by
  decide +kernel
def t98332 : CertTree := (.conflictDup 0 3 4 6)
theorem t98332_ok : checkTreeNode 12 85 11 [1,10,3,0,5,9,8,7,0,4,2] [] [] t98332 = true := by
  decide +kernel
def t98331 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98331_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,8,7,0,4,2] [10] [] t98331 = true := by
  decide +kernel
def t98330 : CertTree := (.branch false t136922 [(3,t136923),(5,t136924),(8,t136925)])
theorem t98330_ok : checkTreeNode 12 85 11 [1,9,3,0,5,0,8,7,0,4,2] [] [] t98330 = true := by
  dsimp only [t98330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136922_ok,t136923_ok,t136924_ok,t136925_ok]
  decide +kernel
def t98329 : CertTree := (.conflictDup 6 8 8 11)
theorem t98329_ok : checkTreeNode 12 85 11 [1,0,3,0,5,8,9,7,10,4,2] [] [] t98329 = true := by
  decide +kernel
def t98328 : CertTree := (.conflictDup 2 4 4 6)
theorem t98328_ok : checkTreeNode 12 85 11 [1,0,3,10,5,8,9,7,0,4,2] [] [] t98328 = true := by
  decide +kernel
def t98327 : CertTree := (.conflictDup 1 3 4 6)
theorem t98327_ok : checkTreeNode 12 85 11 [1,10,3,0,5,8,9,7,0,4,2] [] [] t98327 = true := by
  decide +kernel
def t98326 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98326_ok : checkTreeNode 12 85 11 [1,0,3,0,5,8,9,7,0,4,2] [10] [] t98326 = true := by
  decide +kernel
def t98325 : CertTree := (.dual 9999 [(714,p 0x113c631458a41842082102),(2143,p 0x113c63142908),(714,p 0x113463142908)] [])
theorem t98325_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,0,7,10,4,2] [] [] t98325 = true := by
  decide +kernel
def t98324 : CertTree := (.advance 1 3 t136921)
theorem t98324_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,10,7,0,4,2] [] [] t98324 = true := by
  dsimp only [t98324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136921_ok]
  decide +kernel
def t98323 : CertTree := (.advance 1 3 t136920)
theorem t98323_ok : checkTreeNode 12 85 11 [1,8,3,0,5,10,0,7,0,4,2] [] [] t98323 = true := by
  dsimp only [t98323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136920_ok]
  decide +kernel
def t98322 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t98322_ok : checkTreeNode 12 85 11 [1,8,3,10,5,0,0,7,0,4,2] [] [] t98322 = true := by
  decide +kernel
def t98321 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t98321_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,0,7,0,4,2] [10] [] t98321 = true := by
  decide +kernel
def t98320 : CertTree := (.conflictDup 5 7 8 11)
theorem t98320_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,7,8,10,4,2] [] [] t98320 = true := by
  decide +kernel
def t98319 : CertTree := (.conflictDup 3 5 6 8)
theorem t98319_ok : checkTreeNode 12 85 11 [1,0,3,10,5,9,7,8,0,4,2] [] [] t98319 = true := by
  decide +kernel
def t98318 : CertTree := (.conflictDup 0 3 4 6)
theorem t98318_ok : checkTreeNode 12 85 11 [1,10,3,0,5,9,7,8,0,4,2] [] [] t98318 = true := by
  decide +kernel
def t98317 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98317_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,7,8,0,4,2] [10] [] t98317 = true := by
  decide +kernel
def t98316 : CertTree := (.branch false t136916 [(3,t136917),(5,t136918),(8,t136919)])
theorem t98316_ok : checkTreeNode 12 85 11 [1,9,3,0,5,0,7,8,0,4,2] [] [] t98316 = true := by
  dsimp only [t98316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136916_ok,t136917_ok,t136918_ok,t136919_ok]
  decide +kernel
def t98315 : CertTree := (.conflictDup 6 8 8 11)
theorem t98315_ok : checkTreeNode 12 85 11 [1,0,3,0,5,8,7,9,10,4,2] [] [] t98315 = true := by
  decide +kernel
def t98314 : CertTree := (.conflictDup 3 5 5 7)
theorem t98314_ok : checkTreeNode 12 85 11 [1,0,3,10,5,8,7,9,0,4,2] [] [] t98314 = true := by
  decide +kernel
def t98313 : CertTree := (.conflictDup 1 3 4 6)
theorem t98313_ok : checkTreeNode 12 85 11 [1,10,3,0,5,8,7,9,0,4,2] [] [] t98313 = true := by
  decide +kernel
def t98312 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98312_ok : checkTreeNode 12 85 11 [1,0,3,0,5,8,7,9,0,4,2] [10] [] t98312 = true := by
  decide +kernel
def t98311 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t98311_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,7,0,10,4,2] [] [] t98311 = true := by
  decide +kernel
def t98310 : CertTree := (.advance 1 3 t136915)
theorem t98310_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,7,10,0,4,2] [] [] t98310 = true := by
  dsimp only [t98310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136915_ok]
  decide +kernel
def t98309 : CertTree := (.advance 1 3 t136914)
theorem t98309_ok : checkTreeNode 12 85 11 [1,8,3,0,5,10,7,0,0,4,2] [] [] t98309 = true := by
  dsimp only [t98309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136914_ok]
  decide +kernel
def t98308 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t98308_ok : checkTreeNode 12 85 11 [1,8,3,10,5,0,7,0,0,4,2] [] [] t98308 = true := by
  decide +kernel
def t98307 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t98307_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,7,0,0,4,2] [10] [] t98307 = true := by
  decide +kernel
def t98306 : CertTree := (.conflictDup 5 7 8 11)
theorem t98306_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,9,8,10,4,2] [] [] t98306 = true := by
  decide +kernel
def t98305 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t98305_ok : checkTreeNode 12 85 11 [1,0,3,10,5,7,9,8,0,4,2] [] [] t98305 = true := by
  decide +kernel
def t98304 : CertTree := (.advance 0 2 t136913)
theorem t98304_ok : checkTreeNode 12 85 11 [1,10,3,0,5,7,9,8,0,4,2] [] [] t98304 = true := by
  dsimp only [t98304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136913_ok]
  decide +kernel
def t98303 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98303_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,9,8,0,4,2] [10] [] t98303 = true := by
  decide +kernel
def t98302 : CertTree := (.dual 10000 [(1250,p 0xd14830e1882),(1250,p 0xb10830e1882)] [])
theorem t98302_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,8,9,10,4,2] [] [] t98302 = true := by
  decide +kernel
def t98301 : CertTree := (.conflictDup 3 5 5 7)
theorem t98301_ok : checkTreeNode 12 85 11 [1,0,3,10,5,7,8,9,0,4,2] [] [] t98301 = true := by
  decide +kernel
def t98300 : CertTree := (.advance 0 2 t136912)
theorem t98300_ok : checkTreeNode 12 85 11 [1,10,3,0,5,7,8,9,0,4,2] [] [] t98300 = true := by
  dsimp only [t98300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136912_ok]
  decide +kernel
def t98299 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98299_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,8,9,0,4,2] [10] [] t98299 = true := by
  decide +kernel
def t60491 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t60491_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,8,9,7,4,2] [] [] t60491 = true := by
  decide +kernel
def t60490 : CertTree := (.branch false t98335 [(1,t98336),(3,t98337),(7,t98338)])
theorem t60490_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,8,0,7,4,2] [] [] t60490 = true := by
  dsimp only [t60490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98335_ok,t98336_ok,t98337_ok,t98338_ok]
  decide +kernel
def t60489 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t60489_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,8,0,7,4,2] [] [] t60489 = true := by
  decide +kernel
def t60488 : CertTree := (.conflictDup 0 3 8 11)
theorem t60488_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,8,0,7,4,2] [] [] t60488 = true := by
  decide +kernel
def t60487 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60487_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,8,0,7,4,2] [9] [] t60487 = true := by
  decide +kernel
def t60486 : CertTree := (.conflictDup 6 8 8 11)
theorem t60486_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,8,7,9,4,2] [] [] t60486 = true := by
  decide +kernel
def t60485 : CertTree := (.branch false t98331 [(1,t98332),(3,t98333),(8,t98334)])
theorem t60485_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,8,7,0,4,2] [] [] t60485 = true := by
  dsimp only [t60485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98331_ok,t98332_ok,t98333_ok,t98334_ok]
  decide +kernel
def t60484 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60484_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,8,7,0,4,2] [] [] t60484 = true := by
  decide +kernel
def t60483 : CertTree := (.advance 0 2 t98330)
theorem t60483_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,8,7,0,4,2] [] [] t60483 = true := by
  dsimp only [t60483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98330_ok]
  decide +kernel
def t60482 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60482_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,8,7,0,4,2] [9] [] t60482 = true := by
  decide +kernel
def t60481 : CertTree := (.conflictDup 4 6 8 10)
theorem t60481_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,0,7,9,4,2] [] [] t60481 = true := by
  decide +kernel
def t60480 : CertTree := (.branch false t98326 [(1,t98327),(3,t98328),(8,t98329)])
theorem t60480_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,9,7,0,4,2] [] [] t60480 = true := by
  dsimp only [t60480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98326_ok,t98327_ok,t98328_ok,t98329_ok]
  decide +kernel
def t60479 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t60479_ok : checkTreeNode 12 85 10 [1,0,3,9,5,8,0,7,0,4,2] [] [] t60479 = true := by
  decide +kernel
def t60478 : CertTree := (.conflictDup 0 3 4 6)
theorem t60478_ok : checkTreeNode 12 85 10 [1,9,3,0,5,8,0,7,0,4,2] [] [] t60478 = true := by
  decide +kernel
def t60477 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60477_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,0,7,0,4,2] [9] [] t60477 = true := by
  decide +kernel
def t60476 : CertTree := (.branch false t98321 [(3,t98322),(5,t98323),(6,t98324),(8,t98325)])
theorem t60476_ok : checkTreeNode 12 85 10 [1,8,3,0,5,0,0,7,0,4,2] [] [] t60476 = true := by
  dsimp only [t60476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98321_ok,t98322_ok,t98323_ok,t98324_ok,t98325_ok]
  decide +kernel
def t60475 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t60475_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,9,8,4,2] [] [] t60475 = true := by
  decide +kernel
def t60474 : CertTree := (.conflictDup 4 6 8 11)
theorem t60474_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,7,0,8,4,2] [] [] t60474 = true := by
  decide +kernel
def t60473 : CertTree := (.conflictDup 3 5 8 11)
theorem t60473_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,7,0,8,4,2] [] [] t60473 = true := by
  decide +kernel
def t60472 : CertTree := (.conflictDup 1 3 8 10)
theorem t60472_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,7,0,8,4,2] [] [] t60472 = true := by
  decide +kernel
def t60471 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60471_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,0,8,4,2] [9] [] t60471 = true := by
  decide +kernel
def t60470 : CertTree := (.conflictDup 6 8 8 11)
theorem t60470_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,8,9,4,2] [] [] t60470 = true := by
  decide +kernel
def t60469 : CertTree := (.branch false t98317 [(1,t98318),(3,t98319),(8,t98320)])
theorem t60469_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,7,8,0,4,2] [] [] t60469 = true := by
  dsimp only [t60469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98317_ok,t98318_ok,t98319_ok,t98320_ok]
  decide +kernel
def t60468 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60468_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,7,8,0,4,2] [] [] t60468 = true := by
  decide +kernel
def t60467 : CertTree := (.advance 0 2 t98316)
theorem t60467_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,7,8,0,4,2] [] [] t60467 = true := by
  dsimp only [t60467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98316_ok]
  decide +kernel
def t60466 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60466_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,8,0,4,2] [9] [] t60466 = true := by
  decide +kernel
def t60465 : CertTree := (.conflictDup 5 7 8 11)
theorem t60465_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,7,0,9,4,2] [] [] t60465 = true := by
  decide +kernel
def t60464 : CertTree := (.branch false t98312 [(1,t98313),(3,t98314),(8,t98315)])
theorem t60464_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,7,9,0,4,2] [] [] t60464 = true := by
  dsimp only [t60464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98312_ok,t98313_ok,t98314_ok,t98315_ok]
  decide +kernel
def t60463 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60463_ok : checkTreeNode 12 85 10 [1,0,3,9,5,8,7,0,0,4,2] [] [] t60463 = true := by
  decide +kernel
def t60462 : CertTree := (.conflictDup 0 3 4 6)
theorem t60462_ok : checkTreeNode 12 85 10 [1,9,3,0,5,8,7,0,0,4,2] [] [] t60462 = true := by
  decide +kernel
def t60461 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60461_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,7,0,0,4,2] [9] [] t60461 = true := by
  decide +kernel
def t60460 : CertTree := (.branch false t98307 [(3,t98308),(5,t98309),(7,t98310),(8,t98311)])
theorem t60460_ok : checkTreeNode 12 85 10 [1,8,3,0,5,0,7,0,0,4,2] [] [] t60460 = true := by
  dsimp only [t60460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98307_ok,t98308_ok,t98309_ok,t98310_ok,t98311_ok]
  decide +kernel
def t60459 : CertTree := (.dual 4 [(1,p 0x111ce60e728b14830e1882)] [])
theorem t60459_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,0,8,9,4,2] [] [] t60459 = true := by
  decide +kernel
def t60458 : CertTree := (.branch false t98303 [(1,t98304),(3,t98305),(8,t98306)])
theorem t60458_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,9,8,0,4,2] [] [] t60458 = true := by
  dsimp only [t60458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98303_ok,t98304_ok,t98305_ok,t98306_ok]
  decide +kernel
def t60457 : CertTree := (.conflictDup 2 4 4 6)
theorem t60457_ok : checkTreeNode 12 85 10 [1,0,3,9,5,7,0,8,0,4,2] [] [] t60457 = true := by
  decide +kernel
def t60456 : CertTree := (.conflictDup 1 3 4 6)
theorem t60456_ok : checkTreeNode 12 85 10 [1,9,3,0,5,7,0,8,0,4,2] [] [] t60456 = true := by
  decide +kernel
def t60455 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60455_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,0,8,0,4,2] [9] [] t60455 = true := by
  decide +kernel
def t60454 : CertTree := (.conflictDup 5 7 8 11)
theorem t60454_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,8,0,9,4,2] [] [] t60454 = true := by
  decide +kernel
def t60453 : CertTree := (.branch false t98299 [(1,t98300),(3,t98301),(8,t98302)])
theorem t60453_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,8,9,0,4,2] [] [] t60453 = true := by
  dsimp only [t60453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98299_ok,t98300_ok,t98301_ok,t98302_ok]
  decide +kernel
def t60452 : CertTree := (.conflictDup 2 4 4 6)
theorem t60452_ok : checkTreeNode 12 85 10 [1,0,3,9,5,7,8,0,0,4,2] [] [] t60452 = true := by
  decide +kernel
def t60451 : CertTree := (.conflictDup 1 3 4 6)
theorem t60451_ok : checkTreeNode 12 85 10 [1,9,3,0,5,7,8,0,0,4,2] [] [] t60451 = true := by
  decide +kernel
def t60450 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60450_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,8,0,0,4,2] [9] [] t60450 = true := by
  decide +kernel
def t32109 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t32109_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,0,8,7,4,2] [] [] t32109 = true := by
  decide +kernel
def t32108 : CertTree := (.branch false t60487 [(1,t60488),(3,t60489),(5,t60490),(7,t60491)])
theorem t32108_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,8,0,7,4,2] [] [] t32108 = true := by
  dsimp only [t32108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60487_ok,t60488_ok,t60489_ok,t60490_ok,t60491_ok]
  decide +kernel
def t32107 : CertTree := (.conflictDup 4 6 8 11)
theorem t32107_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,0,0,7,4,2] [] [] t32107 = true := by
  decide +kernel
def t32106 : CertTree := (.conflictDup 3 5 8 11)
theorem t32106_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,0,0,7,4,2] [] [] t32106 = true := by
  decide +kernel
def t32105 : CertTree := (.conflictDup 1 3 8 10)
theorem t32105_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,0,0,7,4,2] [] [] t32105 = true := by
  decide +kernel
def t32104 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t32104_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,0,0,7,4,2] [8] [] t32104 = true := by
  decide +kernel
def t32103 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t32103_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,0,7,8,4,2] [] [] t32103 = true := by
  decide +kernel
def t32102 : CertTree := (.branch false t60482 [(1,t60483),(3,t60484),(5,t60485),(8,t60486)])
theorem t32102_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,8,7,0,4,2] [] [] t32102 = true := by
  dsimp only [t32102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60482_ok,t60483_ok,t60484_ok,t60485_ok,t60486_ok]
  decide +kernel
def t32101 : CertTree := (.branch false t60477 [(1,t60478),(3,t60479),(6,t60480),(8,t60481)])
theorem t32101_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,0,7,0,4,2] [] [] t32101 = true := by
  dsimp only [t32101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60477_ok,t60478_ok,t60479_ok,t60480_ok,t60481_ok]
  decide +kernel
def t32100 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32100_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,0,7,0,4,2] [] [] t32100 = true := by
  decide +kernel
def t32099 : CertTree := (.advance 0 2 t60476)
theorem t32099_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,0,7,0,4,2] [] [] t32099 = true := by
  dsimp only [t32099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60476_ok]
  decide +kernel
def t32098 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32098_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,0,7,0,4,2] [8] [] t32098 = true := by
  decide +kernel
def t32097 : CertTree := (.branch false t60471 [(1,t60472),(3,t60473),(5,t60474),(7,t60475)])
theorem t32097_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,7,0,8,4,2] [] [] t32097 = true := by
  dsimp only [t32097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60471_ok,t60472_ok,t60473_ok,t60474_ok,t60475_ok]
  decide +kernel
def t32096 : CertTree := (.branch false t60466 [(1,t60467),(3,t60468),(5,t60469),(8,t60470)])
theorem t32096_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,7,8,0,4,2] [] [] t32096 = true := by
  dsimp only [t32096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60466_ok,t60467_ok,t60468_ok,t60469_ok,t60470_ok]
  decide +kernel
def t32095 : CertTree := (.branch false t60461 [(1,t60462),(3,t60463),(7,t60464),(8,t60465)])
theorem t32095_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,7,0,0,4,2] [] [] t32095 = true := by
  dsimp only [t32095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60461_ok,t60462_ok,t60463_ok,t60464_ok,t60465_ok]
  decide +kernel
def t32094 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t32094_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,7,0,0,4,2] [] [] t32094 = true := by
  decide +kernel
def t32093 : CertTree := (.advance 0 2 t60460)
theorem t32093_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,7,0,0,4,2] [] [] t32093 = true := by
  dsimp only [t32093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60460_ok]
  decide +kernel
def t32092 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t32092_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,7,0,0,4,2] [8] [] t32092 = true := by
  decide +kernel
def t32091 : CertTree := (.conflictDup 4 6 8 10)
theorem t32091_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,0,8,4,2] [] [] t32091 = true := by
  decide +kernel
def t32090 : CertTree := (.branch false t60455 [(1,t60456),(3,t60457),(6,t60458),(8,t60459)])
theorem t32090_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,8,0,4,2] [] [] t32090 = true := by
  dsimp only [t32090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60455_ok,t60456_ok,t60457_ok,t60458_ok,t60459_ok]
  decide +kernel
def t32089 : CertTree := (.branch false t60450 [(1,t60451),(3,t60452),(7,t60453),(8,t60454)])
theorem t32089_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,8,0,0,4,2] [] [] t32089 = true := by
  dsimp only [t32089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60450_ok,t60451_ok,t60452_ok,t60453_ok,t60454_ok]
  decide +kernel
def t32088 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t32088_ok : checkTreeNode 12 85 9 [1,0,3,8,5,7,0,0,0,4,2] [] [] t32088 = true := by
  decide +kernel
def t32087 : CertTree := (.conflictDup 0 3 4 6)
theorem t32087_ok : checkTreeNode 12 85 9 [1,8,3,0,5,7,0,0,0,4,2] [] [] t32087 = true := by
  decide +kernel
def t32086 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t32086_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,0,0,4,2] [8] [] t32086 = true := by
  decide +kernel
def t16116 : CertTree := (.branch false t32104 [(1,t32105),(3,t32106),(5,t32107),(6,t32108),(7,t32109)])
theorem t16116_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,0,7,4,2] [] [] t16116 = true := by
  dsimp only [t16116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32104_ok,t32105_ok,t32106_ok,t32107_ok,t32108_ok,t32109_ok]
  decide +kernel
def t16115 : CertTree := (.branch false t32098 [(1,t32099),(3,t32100),(5,t32101),(6,t32102),(8,t32103)])
theorem t16115_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,7,0,4,2] [] [] t16115 = true := by
  dsimp only [t16115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32098_ok,t32099_ok,t32100_ok,t32101_ok,t32102_ok,t32103_ok]
  decide +kernel
def t16114 : CertTree := (.branch false t32092 [(1,t32093),(3,t32094),(5,t32095),(7,t32096),(8,t32097)])
theorem t16114_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,7,0,0,4,2] [] [] t16114 = true := by
  dsimp only [t16114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32092_ok,t32093_ok,t32094_ok,t32095_ok,t32096_ok,t32097_ok]
  decide +kernel
def t16113 : CertTree := (.branch false t32086 [(1,t32087),(3,t32088),(6,t32089),(7,t32090),(8,t32091)])
theorem t16113_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,0,0,0,4,2] [] [] t16113 = true := by
  dsimp only [t16113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32086_ok,t32087_ok,t32088_ok,t32089_ok,t32090_ok,t32091_ok]
  decide +kernel
def t16112 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t16112_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,0,0,0,4,2] [] [] t16112 = true := by
  decide +kernel
def t16111 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t16111_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,0,0,0,4,2] [] [] t16111 = true := by
  decide +kernel
def t16110 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t16110_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,0,0,4,2] [7] [] t16110 = true := by
  decide +kernel
def t7434 : CertTree := (.branch false t16110 [(1,t16111),(3,t16112),(5,t16113),(6,t16114),(7,t16115),(8,t16116)])
theorem t7434_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,0,0,0,4,2] [] [] t7434 = true := by
  dsimp only [t7434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16110_ok,t16111_ok,t16112_ok,t16113_ok,t16114_ok,t16115_ok,t16116_ok]
  decide +kernel
def t2891 : CertTree := (.advance 9 11 t7434)
theorem t2891_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,0,0,0,4,2] [] [] t2891 = true := by
  dsimp only [t2891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7434_ok]
  decide +kernel
end Pure12L85
