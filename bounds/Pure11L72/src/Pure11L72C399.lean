import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220548 : CertTree := (.conflictDup 1 4 7 9)
theorem t220548_ok : checkTreeNode 11 72 15 [1,6,2,14,4,11,5,12,10,3] [] [] t220548 = true := by
  decide +kernel
def t220547 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t220547_ok : checkTreeNode 11 72 15 [1,6,2,0,4,11,5,12,10,3] [14] [] t220547 = true := by
  decide +kernel
def t220546 : CertTree := (.conflictDup 0 4 7 10)
theorem t220546_ok : checkTreeNode 11 72 15 [1,5,2,14,4,12,11,9,10,3] [] [] t220546 = true := by
  decide +kernel
def t220545 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220545_ok : checkTreeNode 11 72 15 [1,5,2,0,4,12,11,9,10,3] [14] [] t220545 = true := by
  decide +kernel
def t220544 : CertTree := (.conflictDup 0 4 7 10)
theorem t220544_ok : checkTreeNode 11 72 15 [1,5,2,14,4,11,12,9,10,3] [] [] t220544 = true := by
  decide +kernel
def t220543 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220543_ok : checkTreeNode 11 72 15 [1,5,2,0,4,11,12,9,10,3] [14] [] t220543 = true := by
  decide +kernel
def t220542 : CertTree := (.conflictDup 1 5 7 10)
theorem t220542_ok : checkTreeNode 11 72 15 [1,5,2,14,4,11,9,12,10,3] [] [] t220542 = true := by
  decide +kernel
def t220541 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220541_ok : checkTreeNode 11 72 15 [1,5,2,0,4,11,9,12,10,3] [14] [] t220541 = true := by
  decide +kernel
def t220540 : CertTree := (.conflictDup 1 5 7 10)
theorem t220540_ok : checkTreeNode 11 72 15 [1,5,2,14,4,9,11,10,12,3] [] [] t220540 = true := by
  decide +kernel
def t220539 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220539_ok : checkTreeNode 11 72 15 [1,5,2,0,4,9,11,10,12,3] [14] [] t220539 = true := by
  decide +kernel
def t208186 : CertTree := (.conflictDup 5 7 7 9)
theorem t208186_ok : checkTreeNode 11 72 14 [1,7,2,0,4,13,5,6,12,3] [] [] t208186 = true := by
  decide +kernel
def t208185 : CertTree := (.conflictDup 2 4 8 10)
theorem t208185_ok : checkTreeNode 11 72 14 [1,7,2,13,4,0,5,6,12,3] [] [] t208185 = true := by
  decide +kernel
def t208184 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208184_ok : checkTreeNode 11 72 14 [1,7,2,0,4,0,5,6,12,3] [13] [] t208184 = true := by
  decide +kernel
def t208183 : CertTree := (.conflictDup 4 6 8 10)
theorem t208183_ok : checkTreeNode 11 72 14 [1,7,2,0,4,12,5,6,13,3] [] [] t208183 = true := by
  decide +kernel
def t208182 : CertTree := (.conflictDup 0 4 5 8)
theorem t208182_ok : checkTreeNode 11 72 14 [1,7,2,13,4,12,5,6,0,3] [] [] t208182 = true := by
  decide +kernel
def t208181 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208181_ok : checkTreeNode 11 72 14 [1,7,2,0,4,12,5,6,0,3] [13] [] t208181 = true := by
  decide +kernel
def t208180 : CertTree := (.branch false t220547 [(3,t220548)])
theorem t208180_ok : checkTreeNode 11 72 14 [1,6,2,0,4,11,5,12,10,3] [] [] t208180 = true := by
  dsimp only [t208180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220547_ok,t220548_ok]
  decide +kernel
def t208179 : CertTree := (.branch false t220545 [(3,t220546)])
theorem t208179_ok : checkTreeNode 11 72 14 [1,5,2,0,4,12,11,9,10,3] [] [] t208179 = true := by
  dsimp only [t208179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220545_ok,t220546_ok]
  decide +kernel
def t208178 : CertTree := (.branch false t220543 [(3,t220544)])
theorem t208178_ok : checkTreeNode 11 72 14 [1,5,2,0,4,11,12,9,10,3] [] [] t208178 = true := by
  dsimp only [t208178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220543_ok,t220544_ok]
  decide +kernel
def t208177 : CertTree := (.conflictDup 1 4 7 9)
theorem t208177_ok : checkTreeNode 11 72 14 [1,5,2,13,4,12,10,9,11,3] [] [] t208177 = true := by
  decide +kernel
def t208176 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t208176_ok : checkTreeNode 11 72 14 [1,5,2,0,4,12,10,9,11,3] [13] [] t208176 = true := by
  decide +kernel
def t208175 : CertTree := (.branch false t220541 [(3,t220542)])
theorem t208175_ok : checkTreeNode 11 72 14 [1,5,2,0,4,11,9,12,10,3] [] [] t208175 = true := by
  dsimp only [t208175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220541_ok,t220542_ok]
  decide +kernel
def t208174 : CertTree := (.branch false t220539 [(3,t220540)])
theorem t208174_ok : checkTreeNode 11 72 14 [1,5,2,0,4,9,11,10,12,3] [] [] t208174 = true := by
  dsimp only [t208174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220539_ok,t220540_ok]
  decide +kernel
def t208173 : CertTree := (.conflictDup 3 6 6 10)
theorem t208173_ok : checkTreeNode 11 72 14 [1,0,2,9,10,6,13,5,3,4] [] [] t208173 = true := by
  decide +kernel
def t208172 : CertTree := (.conflictDup 0 3 4 6)
theorem t208172_ok : checkTreeNode 11 72 14 [1,13,2,9,10,6,0,5,3,4] [] [] t208172 = true := by
  decide +kernel
def t208171 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208171_ok : checkTreeNode 11 72 14 [1,0,2,9,10,6,0,5,3,4] [13] [] t208171 = true := by
  decide +kernel
def t208170 : CertTree := (.conflictDup 3 6 6 10)
theorem t208170_ok : checkTreeNode 11 72 14 [1,0,2,9,6,10,13,5,3,4] [] [] t208170 = true := by
  decide +kernel
def t208169 : CertTree := (.conflictDup 0 3 4 6)
theorem t208169_ok : checkTreeNode 11 72 14 [1,13,2,9,6,10,0,5,3,4] [] [] t208169 = true := by
  decide +kernel
def t208168 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208168_ok : checkTreeNode 11 72 14 [1,0,2,9,6,10,0,5,3,4] [13] [] t208168 = true := by
  decide +kernel
def t184846 : CertTree := (.branch false t208184 [(3,t208185),(5,t208186)])
theorem t184846_ok : checkTreeNode 11 72 13 [1,7,2,0,4,0,5,6,12,3] [] [] t184846 = true := by
  dsimp only [t184846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208184_ok,t208185_ok,t208186_ok]
  decide +kernel
def t184845 : CertTree := (.branch false t208181 [(3,t208182),(8,t208183)])
theorem t184845_ok : checkTreeNode 11 72 13 [1,7,2,0,4,12,5,6,0,3] [] [] t184845 = true := by
  dsimp only [t184845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208181_ok,t208182_ok,t208183_ok]
  decide +kernel
def t184844 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t184844_ok : checkTreeNode 11 72 13 [1,7,2,12,4,0,5,6,0,3] [] [] t184844 = true := by
  decide +kernel
def t184843 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t184843_ok : checkTreeNode 11 72 13 [1,7,2,0,4,0,5,6,0,3] [12] [] t184843 = true := by
  decide +kernel
def t184842 : CertTree := (.conflictDup 4 7 7 9)
theorem t184842_ok : checkTreeNode 11 72 13 [1,6,2,0,4,12,5,11,10,3] [] [] t184842 = true := by
  decide +kernel
def t184841 : CertTree := (.conflictDup 1 5 7 10)
theorem t184841_ok : checkTreeNode 11 72 13 [1,6,2,12,4,0,5,11,10,3] [] [] t184841 = true := by
  decide +kernel
def t184840 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184840_ok : checkTreeNode 11 72 13 [1,6,2,0,4,0,5,11,10,3] [12] [] t184840 = true := by
  decide +kernel
def t184839 : CertTree := (.advance 8 10 t208180)
theorem t184839_ok : checkTreeNode 11 72 13 [1,6,2,0,4,11,5,12,10,3] [] [] t184839 = true := by
  dsimp only [t184839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208180_ok]
  decide +kernel
def t184838 : CertTree := (.conflictDup 3 5 5 7)
theorem t184838_ok : checkTreeNode 11 72 13 [1,6,2,12,4,11,5,0,10,3] [] [] t184838 = true := by
  decide +kernel
def t184837 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t184837_ok : checkTreeNode 11 72 13 [1,6,2,0,4,11,5,0,10,3] [12] [] t184837 = true := by
  decide +kernel
def t184836 : CertTree := (.conflictDup 4 7 7 9)
theorem t184836_ok : checkTreeNode 11 72 13 [1,6,2,0,4,12,5,10,11,3] [] [] t184836 = true := by
  decide +kernel
def t184835 : CertTree := (.conflictDup 2 4 8 10)
theorem t184835_ok : checkTreeNode 11 72 13 [1,6,2,12,4,0,5,10,11,3] [] [] t184835 = true := by
  decide +kernel
def t184834 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184834_ok : checkTreeNode 11 72 13 [1,6,2,0,4,0,5,10,11,3] [12] [] t184834 = true := by
  decide +kernel
def t184833 : CertTree := (.conflictDup 5 7 8 10)
theorem t184833_ok : checkTreeNode 11 72 13 [1,6,2,0,4,10,5,11,12,3] [] [] t184833 = true := by
  decide +kernel
def t184832 : CertTree := (.conflictDup 3 5 6 8)
theorem t184832_ok : checkTreeNode 11 72 13 [1,6,2,12,4,10,5,11,0,3] [] [] t184832 = true := by
  decide +kernel
def t184831 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184831_ok : checkTreeNode 11 72 13 [1,6,2,0,4,10,5,11,0,3] [12] [] t184831 = true := by
  decide +kernel
def t184830 : CertTree := (.advance 8 10 t208179)
theorem t184830_ok : checkTreeNode 11 72 13 [1,5,2,0,4,12,11,9,10,3] [] [] t184830 = true := by
  dsimp only [t184830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208179_ok]
  decide +kernel
def t184829 : CertTree := (.conflictDup 1 4 7 9)
theorem t184829_ok : checkTreeNode 11 72 13 [1,5,2,12,4,0,11,9,10,3] [] [] t184829 = true := by
  decide +kernel
def t184828 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184828_ok : checkTreeNode 11 72 13 [1,5,2,0,4,0,11,9,10,3] [12] [] t184828 = true := by
  decide +kernel
def t184827 : CertTree := (.advance 8 10 t208178)
theorem t184827_ok : checkTreeNode 11 72 13 [1,5,2,0,4,11,12,9,10,3] [] [] t184827 = true := by
  dsimp only [t184827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208178_ok]
  decide +kernel
def t184826 : CertTree := (.conflictDup 1 4 7 9)
theorem t184826_ok : checkTreeNode 11 72 13 [1,5,2,12,4,11,0,9,10,3] [] [] t184826 = true := by
  decide +kernel
def t184825 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t184825_ok : checkTreeNode 11 72 13 [1,5,2,0,4,11,0,9,10,3] [12] [] t184825 = true := by
  decide +kernel
def t184824 : CertTree := (.branch false t208176 [(3,t208177)])
theorem t184824_ok : checkTreeNode 11 72 13 [1,5,2,0,4,12,10,9,11,3] [] [] t184824 = true := by
  dsimp only [t184824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208176_ok,t208177_ok]
  decide +kernel
def t184823 : CertTree := (.conflictDup 2 4 8 10)
theorem t184823_ok : checkTreeNode 11 72 13 [1,5,2,12,4,0,10,9,11,3] [] [] t184823 = true := by
  decide +kernel
def t184822 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184822_ok : checkTreeNode 11 72 13 [1,5,2,0,4,0,10,9,11,3] [12] [] t184822 = true := by
  decide +kernel
def t184821 : CertTree := (.conflictDup 4 6 8 10)
theorem t184821_ok : checkTreeNode 11 72 13 [1,5,2,0,4,11,10,9,12,3] [] [] t184821 = true := by
  decide +kernel
def t184820 : CertTree := (.conflictDup 1 4 6 8)
theorem t184820_ok : checkTreeNode 11 72 13 [1,5,2,12,4,11,10,9,0,3] [] [] t184820 = true := by
  decide +kernel
def t184819 : CertTree := (.dual 4999 [(357,p 0x2a5250292712930949478e41862083102),(2143,p 0x4a52)] [])
theorem t184819_ok : checkTreeNode 11 72 13 [1,5,2,0,4,11,10,9,0,3] [12] [] t184819 = true := by
  decide +kernel
def t184818 : CertTree := (.conflictDup 5 7 7 9)
theorem t184818_ok : checkTreeNode 11 72 13 [1,5,2,0,4,10,11,9,12,3] [] [] t184818 = true := by
  decide +kernel
def t184817 : CertTree := (.conflictDup 0 4 6 8)
theorem t184817_ok : checkTreeNode 11 72 13 [1,5,2,12,4,10,11,9,0,3] [] [] t184817 = true := by
  decide +kernel
def t184816 : CertTree := (.dual 14 [(1,p 0x2a5250292714930949478e41862083102)] [])
theorem t184816_ok : checkTreeNode 11 72 13 [1,5,2,0,4,10,11,9,0,3] [12] [] t184816 = true := by
  decide +kernel
def t184815 : CertTree := (.conflictDup 5 7 7 9)
theorem t184815_ok : checkTreeNode 11 72 13 [1,5,2,0,4,12,9,11,10,3] [] [] t184815 = true := by
  decide +kernel
def t184814 : CertTree := (.conflictDup 0 5 7 10)
theorem t184814_ok : checkTreeNode 11 72 13 [1,5,2,12,4,0,9,11,10,3] [] [] t184814 = true := by
  decide +kernel
def t184813 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184813_ok : checkTreeNode 11 72 13 [1,5,2,0,4,0,9,11,10,3] [12] [] t184813 = true := by
  decide +kernel
def t184812 : CertTree := (.advance 8 10 t208175)
theorem t184812_ok : checkTreeNode 11 72 13 [1,5,2,0,4,11,9,12,10,3] [] [] t184812 = true := by
  dsimp only [t184812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208175_ok]
  decide +kernel
def t184811 : CertTree := (.conflictDup 0 4 5 7)
theorem t184811_ok : checkTreeNode 11 72 13 [1,5,2,12,4,11,9,0,10,3] [] [] t184811 = true := by
  decide +kernel
def t184810 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t184810_ok : checkTreeNode 11 72 13 [1,5,2,0,4,11,9,0,10,3] [12] [] t184810 = true := by
  decide +kernel
def t184809 : CertTree := (.conflictDup 5 7 7 9)
theorem t184809_ok : checkTreeNode 11 72 13 [1,5,2,0,4,12,9,10,11,3] [] [] t184809 = true := by
  decide +kernel
def t184808 : CertTree := (.conflictDup 2 4 8 10)
theorem t184808_ok : checkTreeNode 11 72 13 [1,5,2,12,4,0,9,10,11,3] [] [] t184808 = true := by
  decide +kernel
def t184807 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184807_ok : checkTreeNode 11 72 13 [1,5,2,0,4,0,9,10,11,3] [12] [] t184807 = true := by
  decide +kernel
def t184806 : CertTree := (.conflictDup 4 6 8 10)
theorem t184806_ok : checkTreeNode 11 72 13 [1,5,2,0,4,11,9,10,12,3] [] [] t184806 = true := by
  decide +kernel
def t184805 : CertTree := (.conflictDup 1 4 6 8)
theorem t184805_ok : checkTreeNode 11 72 13 [1,5,2,12,4,11,9,10,0,3] [] [] t184805 = true := by
  decide +kernel
def t184804 : CertTree := (.dual 14 [(1,p 0x2a5250292714930949478e41862083102)] [])
theorem t184804_ok : checkTreeNode 11 72 13 [1,5,2,0,4,11,9,10,0,3] [12] [] t184804 = true := by
  decide +kernel
def t184803 : CertTree := (.conflictDup 4 7 7 9)
theorem t184803_ok : checkTreeNode 11 72 13 [1,5,2,0,4,10,9,11,12,3] [] [] t184803 = true := by
  decide +kernel
def t184802 : CertTree := (.conflictDup 0 4 6 8)
theorem t184802_ok : checkTreeNode 11 72 13 [1,5,2,12,4,10,9,11,0,3] [] [] t184802 = true := by
  decide +kernel
def t184801 : CertTree := (.dual 11 [(1,p 0x15292814938a49878c41852082902)] [])
theorem t184801_ok : checkTreeNode 11 72 13 [1,5,2,0,4,10,9,11,0,3] [12] [] t184801 = true := by
  decide +kernel
def t184800 : CertTree := (.advance 4 6 t208174)
theorem t184800_ok : checkTreeNode 11 72 13 [1,5,2,0,4,9,11,10,12,3] [] [] t184800 = true := by
  dsimp only [t184800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208174_ok]
  decide +kernel
def t184799 : CertTree := (.conflictDup 0 4 5 7)
theorem t184799_ok : checkTreeNode 11 72 13 [1,5,2,12,4,9,11,10,0,3] [] [] t184799 = true := by
  decide +kernel
def t184798 : CertTree := (.dual 14 [(1,p 0x2a5250292714930949478e41862083102)] [])
theorem t184798_ok : checkTreeNode 11 72 13 [1,5,2,0,4,9,11,10,0,3] [12] [] t184798 = true := by
  decide +kernel
def t184797 : CertTree := (.conflictDup 4 7 7 9)
theorem t184797_ok : checkTreeNode 11 72 13 [1,5,2,0,4,9,10,11,12,3] [] [] t184797 = true := by
  decide +kernel
def t184796 : CertTree := (.conflictDup 1 4 5 7)
theorem t184796_ok : checkTreeNode 11 72 13 [1,5,2,12,4,9,10,11,0,3] [] [] t184796 = true := by
  decide +kernel
def t184795 : CertTree := (.dual 11 [(1,p 0x15292814938a49878c41852082902)] [])
theorem t184795_ok : checkTreeNode 11 72 13 [1,5,2,0,4,9,10,11,0,3] [12] [] t184795 = true := by
  decide +kernel
def t184785 : CertTree := (.branch false t208171 [(1,t208172),(6,t208173)])
theorem t184785_ok : checkTreeNode 11 72 13 [1,0,2,9,10,6,0,5,3,4] [] [] t184785 = true := by
  dsimp only [t184785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208171_ok,t208172_ok,t208173_ok]
  decide +kernel
def t184784 : CertTree := (.branch false t208168 [(1,t208169),(6,t208170)])
theorem t184784_ok : checkTreeNode 11 72 13 [1,0,2,9,6,10,0,5,3,4] [] [] t184784 = true := by
  dsimp only [t184784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208168_ok,t208169_ok,t208170_ok]
  decide +kernel
def t152871 : CertTree := (.branch false t184843 [(3,t184844),(5,t184845),(8,t184846)])
theorem t152871_ok : checkTreeNode 11 72 12 [1,7,2,0,4,0,5,6,0,3] [] [] t152871 = true := by
  dsimp only [t152871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184843_ok,t184844_ok,t184845_ok,t184846_ok]
  decide +kernel
def t152870 : CertTree := (.branch false t184840 [(3,t184841),(5,t184842)])
theorem t152870_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,5,11,10,3] [] [] t152870 = true := by
  dsimp only [t152870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184840_ok,t184841_ok,t184842_ok]
  decide +kernel
def t152869 : CertTree := (.branch false t184837 [(3,t184838),(7,t184839)])
theorem t152869_ok : checkTreeNode 11 72 12 [1,6,2,0,4,11,5,0,10,3] [] [] t152869 = true := by
  dsimp only [t152869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184837_ok,t184838_ok,t184839_ok]
  decide +kernel
def t152868 : CertTree := (.conflictDup 2 4 8 10)
theorem t152868_ok : checkTreeNode 11 72 12 [1,6,2,11,4,0,5,0,10,3] [] [] t152868 = true := by
  decide +kernel
def t152867 : CertTree := (.dual 10004 [(556,p 0x2a520e44831478a41852082902),(1111,p 0xa92838f1cc5162906)] [])
theorem t152867_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,5,0,10,3] [11] [] t152867 = true := by
  decide +kernel
def t152866 : CertTree := (.branch false t184834 [(3,t184835),(5,t184836)])
theorem t152866_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,5,10,11,3] [] [] t152866 = true := by
  dsimp only [t152866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184834_ok,t184835_ok,t184836_ok]
  decide +kernel
def t152865 : CertTree := (.conflictDup 4 6 6 8)
theorem t152865_ok : checkTreeNode 11 72 12 [1,6,2,0,4,11,5,10,0,3] [] [] t152865 = true := by
  decide +kernel
def t152864 : CertTree := (.conflictDup 3 5 6 8)
theorem t152864_ok : checkTreeNode 11 72 12 [1,6,2,11,4,0,5,10,0,3] [] [] t152864 = true := by
  decide +kernel
def t152863 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t152863_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,5,10,0,3] [11] [] t152863 = true := by
  decide +kernel
def t152862 : CertTree := (.conflictDup 4 6 8 10)
theorem t152862_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,5,0,11,3] [] [] t152862 = true := by
  decide +kernel
def t152861 : CertTree := (.branch false t184831 [(3,t184832),(8,t184833)])
theorem t152861_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,5,11,0,3] [] [] t152861 = true := by
  dsimp only [t152861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184831_ok,t184832_ok,t184833_ok]
  decide +kernel
def t152860 : CertTree := (.conflictDup 3 5 5 7)
theorem t152860_ok : checkTreeNode 11 72 12 [1,6,2,11,4,10,5,0,0,3] [] [] t152860 = true := by
  decide +kernel
def t152859 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t152859_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,5,0,0,3] [11] [] t152859 = true := by
  decide +kernel
def t152858 : CertTree := (.branch false t184828 [(3,t184829),(5,t184830)])
theorem t152858_ok : checkTreeNode 11 72 12 [1,5,2,0,4,0,11,9,10,3] [] [] t152858 = true := by
  dsimp only [t152858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184828_ok,t184829_ok,t184830_ok]
  decide +kernel
def t152857 : CertTree := (.branch false t184825 [(3,t184826),(6,t184827)])
theorem t152857_ok : checkTreeNode 11 72 12 [1,5,2,0,4,11,0,9,10,3] [] [] t152857 = true := by
  dsimp only [t152857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184825_ok,t184826_ok,t184827_ok]
  decide +kernel
def t152856 : CertTree := (.conflictDup 2 4 8 10)
theorem t152856_ok : checkTreeNode 11 72 12 [1,5,2,11,4,0,0,9,10,3] [] [] t152856 = true := by
  decide +kernel
def t152855 : CertTree := (.dual 4 [(1,p 0x78c630420c2104),(3,p 0x1e318c)] [])
theorem t152855_ok : checkTreeNode 11 72 12 [1,5,2,0,4,0,0,9,10,3] [11] [] t152855 = true := by
  decide +kernel
def t152854 : CertTree := (.branch false t184822 [(3,t184823),(5,t184824)])
theorem t152854_ok : checkTreeNode 11 72 12 [1,5,2,0,4,0,10,9,11,3] [] [] t152854 = true := by
  dsimp only [t152854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184822_ok,t184823_ok,t184824_ok]
  decide +kernel
def t152853 : CertTree := (.branch false t184819 [(3,t184820),(8,t184821)])
theorem t152853_ok : checkTreeNode 11 72 12 [1,5,2,0,4,11,10,9,0,3] [] [] t152853 = true := by
  dsimp only [t152853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184819_ok,t184820_ok,t184821_ok]
  decide +kernel
def t152852 : CertTree := (.conflictDup 0 4 6 8)
theorem t152852_ok : checkTreeNode 11 72 12 [1,5,2,11,4,0,10,9,0,3] [] [] t152852 = true := by
  decide +kernel
def t152851 : CertTree := (.dual 10002 [(1667,p 0x54a4a04a4e44631458a41842082102),(833,p 0x4c94a0318c)] [])
theorem t152851_ok : checkTreeNode 11 72 12 [1,5,2,0,4,0,10,9,0,3] [11] [] t152851 = true := by
  decide +kernel
def t152850 : CertTree := (.conflictDup 4 6 8 10)
theorem t152850_ok : checkTreeNode 11 72 12 [1,5,2,0,4,10,0,9,11,3] [] [] t152850 = true := by
  decide +kernel
def t152849 : CertTree := (.branch false t184816 [(3,t184817),(8,t184818)])
theorem t152849_ok : checkTreeNode 11 72 12 [1,5,2,0,4,10,11,9,0,3] [] [] t152849 = true := by
  dsimp only [t152849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184816_ok,t184817_ok,t184818_ok]
  decide +kernel
def t152848 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t152848_ok : checkTreeNode 11 72 12 [1,5,2,11,4,10,0,9,0,3] [] [] t152848 = true := by
  decide +kernel
def t152847 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152847_ok : checkTreeNode 11 72 12 [1,5,2,0,4,10,0,9,0,3] [11] [] t152847 = true := by
  decide +kernel
def t152846 : CertTree := (.branch false t184813 [(3,t184814),(5,t184815)])
theorem t152846_ok : checkTreeNode 11 72 12 [1,5,2,0,4,0,9,11,10,3] [] [] t152846 = true := by
  dsimp only [t152846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184813_ok,t184814_ok,t184815_ok]
  decide +kernel
def t152845 : CertTree := (.branch false t184810 [(3,t184811),(7,t184812)])
theorem t152845_ok : checkTreeNode 11 72 12 [1,5,2,0,4,11,9,0,10,3] [] [] t152845 = true := by
  dsimp only [t152845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184810_ok,t184811_ok,t184812_ok]
  decide +kernel
def t152844 : CertTree := (.conflictDup 2 4 8 10)
theorem t152844_ok : checkTreeNode 11 72 12 [1,5,2,11,4,0,9,0,10,3] [] [] t152844 = true := by
  decide +kernel
def t152843 : CertTree := (.dual 10004 [(556,p 0x2a520e44831478a41852082902),(1111,p 0xa92838f1cc5162906)] [])
theorem t152843_ok : checkTreeNode 11 72 12 [1,5,2,0,4,0,9,0,10,3] [11] [] t152843 = true := by
  decide +kernel
def t152842 : CertTree := (.branch false t184807 [(3,t184808),(5,t184809)])
theorem t152842_ok : checkTreeNode 11 72 12 [1,5,2,0,4,0,9,10,11,3] [] [] t152842 = true := by
  dsimp only [t152842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184807_ok,t184808_ok,t184809_ok]
  decide +kernel
def t152841 : CertTree := (.branch false t184804 [(3,t184805),(8,t184806)])
theorem t152841_ok : checkTreeNode 11 72 12 [1,5,2,0,4,11,9,10,0,3] [] [] t152841 = true := by
  dsimp only [t152841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184804_ok,t184805_ok,t184806_ok]
  decide +kernel
def t152840 : CertTree := (.conflictDup 0 4 6 8)
theorem t152840_ok : checkTreeNode 11 72 12 [1,5,2,11,4,0,9,10,0,3] [] [] t152840 = true := by
  decide +kernel
def t152839 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t152839_ok : checkTreeNode 11 72 12 [1,5,2,0,4,0,9,10,0,3] [11] [] t152839 = true := by
  decide +kernel
def t152838 : CertTree := (.conflictDup 4 6 8 10)
theorem t152838_ok : checkTreeNode 11 72 12 [1,5,2,0,4,10,9,0,11,3] [] [] t152838 = true := by
  decide +kernel
def t152837 : CertTree := (.branch false t184801 [(3,t184802),(8,t184803)])
theorem t152837_ok : checkTreeNode 11 72 12 [1,5,2,0,4,10,9,11,0,3] [] [] t152837 = true := by
  dsimp only [t152837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184801_ok,t184802_ok,t184803_ok]
  decide +kernel
def t152836 : CertTree := (.conflictDup 0 4 5 7)
theorem t152836_ok : checkTreeNode 11 72 12 [1,5,2,11,4,10,9,0,0,3] [] [] t152836 = true := by
  decide +kernel
def t152835 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t152835_ok : checkTreeNode 11 72 12 [1,5,2,0,4,10,9,0,0,3] [11] [] t152835 = true := by
  decide +kernel
def t152834 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t152834_ok : checkTreeNode 11 72 12 [1,5,2,0,4,9,0,10,11,3] [] [] t152834 = true := by
  decide +kernel
def t152833 : CertTree := (.branch false t184798 [(3,t184799),(8,t184800)])
theorem t152833_ok : checkTreeNode 11 72 12 [1,5,2,0,4,9,11,10,0,3] [] [] t152833 = true := by
  dsimp only [t152833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184798_ok,t184799_ok,t184800_ok]
  decide +kernel
def t152832 : CertTree := (.conflictDup 2 4 4 6)
theorem t152832_ok : checkTreeNode 11 72 12 [1,5,2,11,4,9,0,10,0,3] [] [] t152832 = true := by
  decide +kernel
def t152831 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152831_ok : checkTreeNode 11 72 12 [1,5,2,0,4,9,0,10,0,3] [11] [] t152831 = true := by
  decide +kernel
def t152830 : CertTree := (.dual 2 [(1,p 0x2108122106),(1,p 0x4210)] [])
theorem t152830_ok : checkTreeNode 11 72 12 [1,5,2,0,4,9,10,0,11,3] [] [] t152830 = true := by
  decide +kernel
def t152829 : CertTree := (.branch false t184795 [(3,t184796),(8,t184797)])
theorem t152829_ok : checkTreeNode 11 72 12 [1,5,2,0,4,9,10,11,0,3] [] [] t152829 = true := by
  dsimp only [t152829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184795_ok,t184796_ok,t184797_ok]
  decide +kernel
def t152828 : CertTree := (.conflictDup 0 4 5 7)
theorem t152828_ok : checkTreeNode 11 72 12 [1,5,2,11,4,9,10,0,0,3] [] [] t152828 = true := by
  decide +kernel
def t152827 : CertTree := (.dual 2 [(1,p 0x2108122106),(1,p 0x4210)] [])
theorem t152827_ok : checkTreeNode 11 72 12 [1,5,2,0,4,9,10,0,0,3] [11] [] t152827 = true := by
  decide +kernel
def t152790 : CertTree := (.advance 7 10 t184785)
theorem t152790_ok : checkTreeNode 11 72 12 [1,0,2,9,10,6,0,5,3,4] [] [] t152790 = true := by
  dsimp only [t152790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184785_ok]
  decide +kernel
def t152789 : CertTree := (.advance 7 10 t184784)
theorem t152789_ok : checkTreeNode 11 72 12 [1,0,2,9,6,10,0,5,3,4] [] [] t152789 = true := by
  dsimp only [t152789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184784_ok]
  decide +kernel
def t114813 : CertTree := (.advance 6 8 t152871)
theorem t114813_ok : checkTreeNode 11 72 11 [1,7,2,0,4,0,5,6,0,3] [] [] t114813 = true := by
  dsimp only [t114813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152871_ok]
  decide +kernel
def t114812 : CertTree := (.branch false t152867 [(3,t152868),(5,t152869),(7,t152870)])
theorem t114812_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,5,0,10,3] [] [] t114812 = true := by
  dsimp only [t114812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152867_ok,t152868_ok,t152869_ok,t152870_ok]
  decide +kernel
def t114811 : CertTree := (.branch false t152863 [(3,t152864),(5,t152865),(8,t152866)])
theorem t114811_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,5,10,0,3] [] [] t114811 = true := by
  dsimp only [t114811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152863_ok,t152864_ok,t152865_ok,t152866_ok]
  decide +kernel
def t114810 : CertTree := (.branch false t152859 [(3,t152860),(7,t152861),(8,t152862)])
theorem t114810_ok : checkTreeNode 11 72 11 [1,6,2,0,4,10,5,0,0,3] [] [] t114810 = true := by
  dsimp only [t114810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152859_ok,t152860_ok,t152861_ok,t152862_ok]
  decide +kernel
def t114809 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t114809_ok : checkTreeNode 11 72 11 [1,6,2,10,4,0,5,0,0,3] [] [] t114809 = true := by
  decide +kernel
def t114808 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t114808_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,5,0,0,3] [10] [] t114808 = true := by
  decide +kernel
def t114807 : CertTree := (.branch false t152855 [(3,t152856),(5,t152857),(6,t152858)])
theorem t114807_ok : checkTreeNode 11 72 11 [1,5,2,0,4,0,0,9,10,3] [] [] t114807 = true := by
  dsimp only [t114807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152855_ok,t152856_ok,t152857_ok,t152858_ok]
  decide +kernel
def t114806 : CertTree := (.branch false t152851 [(3,t152852),(5,t152853),(8,t152854)])
theorem t114806_ok : checkTreeNode 11 72 11 [1,5,2,0,4,0,10,9,0,3] [] [] t114806 = true := by
  dsimp only [t114806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152851_ok,t152852_ok,t152853_ok,t152854_ok]
  decide +kernel
def t114805 : CertTree := (.branch false t152847 [(3,t152848),(6,t152849),(8,t152850)])
theorem t114805_ok : checkTreeNode 11 72 11 [1,5,2,0,4,10,0,9,0,3] [] [] t114805 = true := by
  dsimp only [t114805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152847_ok,t152848_ok,t152849_ok,t152850_ok]
  decide +kernel
def t114804 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t114804_ok : checkTreeNode 11 72 11 [1,5,2,10,4,0,0,9,0,3] [] [] t114804 = true := by
  decide +kernel
def t114803 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t114803_ok : checkTreeNode 11 72 11 [1,5,2,0,4,0,0,9,0,3] [10] [] t114803 = true := by
  decide +kernel
def t114802 : CertTree := (.branch false t152843 [(3,t152844),(5,t152845),(7,t152846)])
theorem t114802_ok : checkTreeNode 11 72 11 [1,5,2,0,4,0,9,0,10,3] [] [] t114802 = true := by
  dsimp only [t114802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152843_ok,t152844_ok,t152845_ok,t152846_ok]
  decide +kernel
def t114801 : CertTree := (.branch false t152839 [(3,t152840),(5,t152841),(8,t152842)])
theorem t114801_ok : checkTreeNode 11 72 11 [1,5,2,0,4,0,9,10,0,3] [] [] t114801 = true := by
  dsimp only [t114801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152839_ok,t152840_ok,t152841_ok,t152842_ok]
  decide +kernel
def t114800 : CertTree := (.branch false t152835 [(3,t152836),(7,t152837),(8,t152838)])
theorem t114800_ok : checkTreeNode 11 72 11 [1,5,2,0,4,10,9,0,0,3] [] [] t114800 = true := by
  dsimp only [t114800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152835_ok,t152836_ok,t152837_ok,t152838_ok]
  decide +kernel
def t114799 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t114799_ok : checkTreeNode 11 72 11 [1,5,2,10,4,0,9,0,0,3] [] [] t114799 = true := by
  decide +kernel
def t114798 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t114798_ok : checkTreeNode 11 72 11 [1,5,2,0,4,0,9,0,0,3] [10] [] t114798 = true := by
  decide +kernel
def t114797 : CertTree := (.conflictDup 4 6 8 10)
theorem t114797_ok : checkTreeNode 11 72 11 [1,5,2,0,4,9,0,0,10,3] [] [] t114797 = true := by
  decide +kernel
def t114796 : CertTree := (.branch false t152831 [(3,t152832),(6,t152833),(8,t152834)])
theorem t114796_ok : checkTreeNode 11 72 11 [1,5,2,0,4,9,0,10,0,3] [] [] t114796 = true := by
  dsimp only [t114796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152831_ok,t152832_ok,t152833_ok,t152834_ok]
  decide +kernel
def t114795 : CertTree := (.branch false t152827 [(3,t152828),(7,t152829),(8,t152830)])
theorem t114795_ok : checkTreeNode 11 72 11 [1,5,2,0,4,9,10,0,0,3] [] [] t114795 = true := by
  dsimp only [t114795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152827_ok,t152828_ok,t152829_ok,t152830_ok]
  decide +kernel
def t114794 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t114794_ok : checkTreeNode 11 72 11 [1,5,2,10,4,9,0,0,0,3] [] [] t114794 = true := by
  decide +kernel
def t114793 : CertTree := (.dual 9999 [(833,p 0x54a4a0990730839468c41852082902),(1667,p 0x14948739c2108),(2500,p 0x94a439ce)] [])
theorem t114793_ok : checkTreeNode 11 72 11 [1,5,2,0,4,9,0,0,0,3] [10] [] t114793 = true := by
  decide +kernel
def t114732 : CertTree := (.conflictDup 4 6 6 8)
theorem t114732_ok : checkTreeNode 11 72 11 [1,0,2,0,9,6,10,5,3,4] [] [] t114732 = true := by
  decide +kernel
def t114731 : CertTree := (.conflictDup 2 4 7 10)
theorem t114731_ok : checkTreeNode 11 72 11 [1,0,2,10,9,6,0,5,3,4] [] [] t114731 = true := by
  decide +kernel
def t114730 : CertTree := (.conflictDup 1 3 7 10)
theorem t114730_ok : checkTreeNode 11 72 11 [1,10,2,0,9,6,0,5,3,4] [] [] t114730 = true := by
  decide +kernel
def t114729 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114729_ok : checkTreeNode 11 72 11 [1,0,2,0,9,6,0,5,3,4] [10] [] t114729 = true := by
  decide +kernel
def t114728 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114728_ok : checkTreeNode 11 72 11 [1,0,2,9,0,6,10,5,3,4] [] [] t114728 = true := by
  decide +kernel
def t114727 : CertTree := (.advance 2 4 t152790)
theorem t114727_ok : checkTreeNode 11 72 11 [1,0,2,9,10,6,0,5,3,4] [] [] t114727 = true := by
  dsimp only [t114727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152790_ok]
  decide +kernel
def t114726 : CertTree := (.conflictDup 1 3 7 10)
theorem t114726_ok : checkTreeNode 11 72 11 [1,10,2,9,0,6,0,5,3,4] [] [] t114726 = true := by
  decide +kernel
def t114725 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114725_ok : checkTreeNode 11 72 11 [1,0,2,9,0,6,0,5,3,4] [10] [] t114725 = true := by
  decide +kernel
def t114724 : CertTree := (.conflictDup 4 6 6 8)
theorem t114724_ok : checkTreeNode 11 72 11 [1,0,2,0,6,9,10,5,3,4] [] [] t114724 = true := by
  decide +kernel
def t114723 : CertTree := (.conflictDup 2 4 7 10)
theorem t114723_ok : checkTreeNode 11 72 11 [1,0,2,10,6,9,0,5,3,4] [] [] t114723 = true := by
  decide +kernel
def t114722 : CertTree := (.conflictDup 1 3 7 10)
theorem t114722_ok : checkTreeNode 11 72 11 [1,10,2,0,6,9,0,5,3,4] [] [] t114722 = true := by
  decide +kernel
def t114721 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114721_ok : checkTreeNode 11 72 11 [1,0,2,0,6,9,0,5,3,4] [10] [] t114721 = true := by
  decide +kernel
def t114720 : CertTree := (.conflictDup 3 5 6 8)
theorem t114720_ok : checkTreeNode 11 72 11 [1,0,2,9,6,0,10,5,3,4] [] [] t114720 = true := by
  decide +kernel
def t114719 : CertTree := (.advance 2 4 t152789)
theorem t114719_ok : checkTreeNode 11 72 11 [1,0,2,9,6,10,0,5,3,4] [] [] t114719 = true := by
  dsimp only [t114719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152789_ok]
  decide +kernel
def t114718 : CertTree := (.conflictDup 1 3 7 10)
theorem t114718_ok : checkTreeNode 11 72 11 [1,10,2,9,6,0,0,5,3,4] [] [] t114718 = true := by
  decide +kernel
def t114717 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t114717_ok : checkTreeNode 11 72 11 [1,0,2,9,6,0,0,5,3,4] [10] [] t114717 = true := by
  decide +kernel
def t76060 : CertTree := (.advance 0 3 t114813)
theorem t76060_ok : checkTreeNode 11 72 10 [1,7,2,0,4,0,5,6,0,3] [] [] t76060 = true := by
  dsimp only [t76060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114813_ok]
  decide +kernel
def t76059 : CertTree := (.branch false t114808 [(3,t114809),(5,t114810),(7,t114811),(8,t114812)])
theorem t76059_ok : checkTreeNode 11 72 10 [1,6,2,0,4,0,5,0,0,3] [] [] t76059 = true := by
  dsimp only [t76059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114808_ok,t114809_ok,t114810_ok,t114811_ok,t114812_ok]
  decide +kernel
def t76058 : CertTree := (.dual 8 [(1,p 0x5513c731458a41852082902),(4,p 0x89e318c)] [])
theorem t76058_ok : checkTreeNode 11 72 10 [1,5,2,0,4,0,0,0,9,3] [] [] t76058 = true := by
  decide +kernel
def t76057 : CertTree := (.branch false t114803 [(3,t114804),(5,t114805),(6,t114806),(8,t114807)])
theorem t76057_ok : checkTreeNode 11 72 10 [1,5,2,0,4,0,0,9,0,3] [] [] t76057 = true := by
  dsimp only [t76057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114803_ok,t114804_ok,t114805_ok,t114806_ok,t114807_ok]
  decide +kernel
def t76056 : CertTree := (.branch false t114798 [(3,t114799),(5,t114800),(7,t114801),(8,t114802)])
theorem t76056_ok : checkTreeNode 11 72 10 [1,5,2,0,4,0,9,0,0,3] [] [] t76056 = true := by
  dsimp only [t76056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114798_ok,t114799_ok,t114800_ok,t114801_ok,t114802_ok]
  decide +kernel
def t76055 : CertTree := (.branch false t114793 [(3,t114794),(6,t114795),(7,t114796),(8,t114797)])
theorem t76055_ok : checkTreeNode 11 72 10 [1,5,2,0,4,9,0,0,0,3] [] [] t76055 = true := by
  dsimp only [t76055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114793_ok,t114794_ok,t114795_ok,t114796_ok,t114797_ok]
  decide +kernel
def t76054 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t76054_ok : checkTreeNode 11 72 10 [1,5,2,9,4,0,0,0,0,3] [] [] t76054 = true := by
  decide +kernel
def t76053 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t76053_ok : checkTreeNode 11 72 10 [1,5,2,0,4,0,0,0,0,3] [9] [] t76053 = true := by
  decide +kernel
def t75956 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t75956_ok : checkTreeNode 11 72 10 [1,0,2,0,0,6,9,5,3,4] [] [] t75956 = true := by
  decide +kernel
def t75955 : CertTree := (.branch false t114729 [(1,t114730),(3,t114731),(6,t114732)])
theorem t75955_ok : checkTreeNode 11 72 10 [1,0,2,0,9,6,0,5,3,4] [] [] t75955 = true := by
  dsimp only [t75955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114729_ok,t114730_ok,t114731_ok,t114732_ok]
  decide +kernel
def t75954 : CertTree := (.branch false t114725 [(1,t114726),(4,t114727),(6,t114728)])
theorem t75954_ok : checkTreeNode 11 72 10 [1,0,2,9,0,6,0,5,3,4] [] [] t75954 = true := by
  dsimp only [t75954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114725_ok,t114726_ok,t114727_ok,t114728_ok]
  decide +kernel
def t75953 : CertTree := (.conflictDup 0 3 7 10)
theorem t75953_ok : checkTreeNode 11 72 10 [1,9,2,0,0,6,0,5,3,4] [] [] t75953 = true := by
  decide +kernel
def t75952 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t75952_ok : checkTreeNode 11 72 10 [1,0,2,0,0,6,0,5,3,4] [9] [] t75952 = true := by
  decide +kernel
def t75951 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t75951_ok : checkTreeNode 11 72 10 [1,0,2,0,6,0,9,5,3,4] [] [] t75951 = true := by
  decide +kernel
def t75950 : CertTree := (.branch false t114721 [(1,t114722),(3,t114723),(6,t114724)])
theorem t75950_ok : checkTreeNode 11 72 10 [1,0,2,0,6,9,0,5,3,4] [] [] t75950 = true := by
  dsimp only [t75950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114721_ok,t114722_ok,t114723_ok,t114724_ok]
  decide +kernel
def t75949 : CertTree := (.branch false t114717 [(1,t114718),(5,t114719),(6,t114720)])
theorem t75949_ok : checkTreeNode 11 72 10 [1,0,2,9,6,0,0,5,3,4] [] [] t75949 = true := by
  dsimp only [t75949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114717_ok,t114718_ok,t114719_ok,t114720_ok]
  decide +kernel
def t75948 : CertTree := (.conflictDup 0 3 7 10)
theorem t75948_ok : checkTreeNode 11 72 10 [1,9,2,0,6,0,0,5,3,4] [] [] t75948 = true := by
  decide +kernel
def t75947 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t75947_ok : checkTreeNode 11 72 10 [1,0,2,0,6,0,0,5,3,4] [9] [] t75947 = true := by
  decide +kernel
def t43113 : CertTree := (.conflictDup 5 7 7 9)
theorem t43113_ok : checkTreeNode 11 72 9 [1,0,2,0,4,8,5,7,6,3] [] [] t43113 = true := by
  decide +kernel
def t43112 : CertTree := (.conflictDup 3 5 6 8)
theorem t43112_ok : checkTreeNode 11 72 9 [1,0,2,8,4,0,5,7,6,3] [] [] t43112 = true := by
  decide +kernel
def t43111 : CertTree := (.conflictDup 0 2 8 10)
theorem t43111_ok : checkTreeNode 11 72 9 [1,8,2,0,4,0,5,7,6,3] [] [] t43111 = true := by
  decide +kernel
def t43110 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t43110_ok : checkTreeNode 11 72 9 [1,0,2,0,4,0,5,7,6,3] [8] [] t43110 = true := by
  decide +kernel
def t43109 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t43109_ok : checkTreeNode 11 72 9 [1,0,2,0,4,7,5,8,6,3] [] [] t43109 = true := by
  decide +kernel
def t43108 : CertTree := (.conflictDup 3 5 5 7)
theorem t43108_ok : checkTreeNode 11 72 9 [1,0,2,8,4,7,5,0,6,3] [] [] t43108 = true := by
  decide +kernel
def t43107 : CertTree := (.conflictDup 0 2 8 10)
theorem t43107_ok : checkTreeNode 11 72 9 [1,8,2,0,4,7,5,0,6,3] [] [] t43107 = true := by
  decide +kernel
def t43106 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t43106_ok : checkTreeNode 11 72 9 [1,0,2,0,4,7,5,0,6,3] [8] [] t43106 = true := by
  decide +kernel
def t43105 : CertTree := (.conflictDup 5 7 7 9)
theorem t43105_ok : checkTreeNode 11 72 9 [1,0,2,0,4,8,5,6,7,3] [] [] t43105 = true := by
  decide +kernel
def t43104 : CertTree := (.conflictDup 2 4 8 10)
theorem t43104_ok : checkTreeNode 11 72 9 [1,0,2,8,4,0,5,6,7,3] [] [] t43104 = true := by
  decide +kernel
def t43103 : CertTree := (.conflictDup 1 3 8 10)
theorem t43103_ok : checkTreeNode 11 72 9 [1,8,2,0,4,0,5,6,7,3] [] [] t43103 = true := by
  decide +kernel
def t43102 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t43102_ok : checkTreeNode 11 72 9 [1,0,2,0,4,0,5,6,7,3] [8] [] t43102 = true := by
  decide +kernel
def t43101 : CertTree := (.advance 1 3 t76060)
theorem t43101_ok : checkTreeNode 11 72 9 [1,7,2,0,4,0,5,6,0,3] [] [] t43101 = true := by
  dsimp only [t43101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76060_ok]
  decide +kernel
def t43100 : CertTree := (.conflictDup 5 7 8 10)
theorem t43100_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,5,7,8,3] [] [] t43100 = true := by
  decide +kernel
def t43099 : CertTree := (.conflictDup 3 5 6 8)
theorem t43099_ok : checkTreeNode 11 72 9 [1,0,2,8,4,6,5,7,0,3] [] [] t43099 = true := by
  decide +kernel
def t43098 : CertTree := (.conflictDup 0 3 5 7)
theorem t43098_ok : checkTreeNode 11 72 9 [1,8,2,0,4,6,5,7,0,3] [] [] t43098 = true := by
  decide +kernel
def t43097 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43097_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,5,7,0,3] [8] [] t43097 = true := by
  decide +kernel
def t43096 : CertTree := (.advance 0 3 t76059)
theorem t43096_ok : checkTreeNode 11 72 9 [1,6,2,0,4,0,5,0,0,3] [] [] t43096 = true := by
  dsimp only [t43096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76059_ok]
  decide +kernel
def t43095 : CertTree := (.conflictDup 5 7 7 9)
theorem t43095_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,8,6,7,3] [] [] t43095 = true := by
  decide +kernel
def t43094 : CertTree := (.conflictDup 2 4 8 10)
theorem t43094_ok : checkTreeNode 11 72 9 [1,0,2,8,4,5,0,6,7,3] [] [] t43094 = true := by
  decide +kernel
def t43093 : CertTree := (.conflictDup 1 3 8 10)
theorem t43093_ok : checkTreeNode 11 72 9 [1,8,2,0,4,5,0,6,7,3] [] [] t43093 = true := by
  decide +kernel
def t43092 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t43092_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,0,6,7,3] [8] [] t43092 = true := by
  decide +kernel
def t43091 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t43091_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,7,6,8,3] [] [] t43091 = true := by
  decide +kernel
def t43090 : CertTree := (.conflictDup 3 5 5 7)
theorem t43090_ok : checkTreeNode 11 72 9 [1,0,2,8,4,5,7,6,0,3] [] [] t43090 = true := by
  decide +kernel
def t43089 : CertTree := (.conflictDup 0 2 4 6)
theorem t43089_ok : checkTreeNode 11 72 9 [1,8,2,0,4,5,7,6,0,3] [] [] t43089 = true := by
  decide +kernel
def t43088 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43088_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,7,6,0,3] [8] [] t43088 = true := by
  decide +kernel
def t43087 : CertTree := (.conflictDup 4 7 7 9)
theorem t43087_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,6,8,7,3] [] [] t43087 = true := by
  decide +kernel
def t43086 : CertTree := (.conflictDup 2 4 8 10)
theorem t43086_ok : checkTreeNode 11 72 9 [1,0,2,8,4,5,6,0,7,3] [] [] t43086 = true := by
  decide +kernel
def t43085 : CertTree := (.conflictDup 1 3 8 10)
theorem t43085_ok : checkTreeNode 11 72 9 [1,8,2,0,4,5,6,0,7,3] [] [] t43085 = true := by
  decide +kernel
def t43084 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t43084_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,6,0,7,3] [8] [] t43084 = true := by
  decide +kernel
def t43083 : CertTree := (.conflictDup 5 7 8 10)
theorem t43083_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,6,7,8,3] [] [] t43083 = true := by
  decide +kernel
def t43082 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t43082_ok : checkTreeNode 11 72 9 [1,0,2,8,4,5,6,7,0,3] [] [] t43082 = true := by
  decide +kernel
def t43081 : CertTree := (.conflictDup 0 3 5 7)
theorem t43081_ok : checkTreeNode 11 72 9 [1,8,2,0,4,5,6,7,0,3] [] [] t43081 = true := by
  decide +kernel
def t43080 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43080_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,6,7,0,3] [8] [] t43080 = true := by
  decide +kernel
def t43079 : CertTree := (.branch false t76053 [(3,t76054),(5,t76055),(6,t76056),(7,t76057),(8,t76058)])
theorem t43079_ok : checkTreeNode 11 72 9 [1,5,2,0,4,0,0,0,0,3] [] [] t43079 = true := by
  dsimp only [t43079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76053_ok,t76054_ok,t76055_ok,t76056_ok,t76057_ok,t76058_ok]
  decide +kernel
def t43024 : CertTree := (.branch false t75952 [(1,t75953),(3,t75954),(4,t75955),(6,t75956)])
theorem t43024_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,0,5,3,4] [] [] t43024 = true := by
  dsimp only [t43024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75952_ok,t75953_ok,t75954_ok,t75955_ok,t75956_ok]
  decide +kernel
def t43023 : CertTree := (.branch false t75947 [(1,t75948),(3,t75949),(5,t75950),(6,t75951)])
theorem t43023_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,0,5,3,4] [] [] t43023 = true := by
  dsimp only [t43023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75947_ok,t75948_ok,t75949_ok,t75950_ok,t75951_ok]
  decide +kernel
def t20902 : CertTree := (.branch false t43110 [(1,t43111),(3,t43112),(5,t43113)])
theorem t20902_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,5,7,6,3] [] [] t20902 = true := by
  dsimp only [t20902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43110_ok,t43111_ok,t43112_ok,t43113_ok]
  decide +kernel
def t20901 : CertTree := (.branch false t43106 [(1,t43107),(3,t43108),(7,t43109)])
theorem t20901_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,5,0,6,3] [] [] t20901 = true := by
  dsimp only [t20901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43106_ok,t43107_ok,t43108_ok,t43109_ok]
  decide +kernel
def t20900 : CertTree := (.conflictDup 2 4 8 10)
theorem t20900_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,5,0,6,3] [] [] t20900 = true := by
  decide +kernel
def t20899 : CertTree := (.conflictDup 1 3 8 10)
theorem t20899_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,5,0,6,3] [] [] t20899 = true := by
  decide +kernel
def t20898 : CertTree := (.dual 9998 [(217,p 0x54a41c990628f1883162882),(1087,p 0x54a41c88e628d1483122082),(435,p 0x10840f18c50e1882)] [])
theorem t20898_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,5,0,6,3] [7] [] t20898 = true := by
  decide +kernel
def t20897 : CertTree := (.branch false t43102 [(1,t43103),(3,t43104),(5,t43105)])
theorem t20897_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,5,6,7,3] [] [] t20897 = true := by
  dsimp only [t20897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43102_ok,t43103_ok,t43104_ok,t43105_ok]
  decide +kernel
def t20896 : CertTree := (.conflictDup 4 6 6 8)
theorem t20896_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,5,6,0,3] [] [] t20896 = true := by
  decide +kernel
def t20895 : CertTree := (.conflictDup 3 5 6 8)
theorem t20895_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,5,6,0,3] [] [] t20895 = true := by
  decide +kernel
def t20894 : CertTree := (.advance 0 2 t43101)
theorem t20894_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,5,6,0,3] [] [] t20894 = true := by
  dsimp only [t20894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43101_ok]
  decide +kernel
def t20893 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t20893_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,5,6,0,3] [7] [] t20893 = true := by
  decide +kernel
def t20892 : CertTree := (.conflictDup 4 6 8 10)
theorem t20892_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,5,0,7,3] [] [] t20892 = true := by
  decide +kernel
def t20891 : CertTree := (.branch false t43097 [(1,t43098),(3,t43099),(8,t43100)])
theorem t20891_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,5,7,0,3] [] [] t20891 = true := by
  dsimp only [t20891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43097_ok,t43098_ok,t43099_ok,t43100_ok]
  decide +kernel
def t20890 : CertTree := (.conflictDup 3 5 5 7)
theorem t20890_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,5,0,0,3] [] [] t20890 = true := by
  decide +kernel
def t20889 : CertTree := (.conflictDup 0 3 4 6)
theorem t20889_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,5,0,0,3] [] [] t20889 = true := by
  decide +kernel
def t20888 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20888_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,5,0,0,3] [7] [] t20888 = true := by
  decide +kernel
def t20887 : CertTree := (.advance 1 3 t43096)
theorem t20887_ok : checkTreeNode 11 72 8 [1,6,2,0,4,0,5,0,0,3] [] [] t20887 = true := by
  dsimp only [t20887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43096_ok]
  decide +kernel
def t20886 : CertTree := (.branch false t43092 [(1,t43093),(3,t43094),(6,t43095)])
theorem t20886_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,0,6,7,3] [] [] t20886 = true := by
  dsimp only [t20886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43092_ok,t43093_ok,t43094_ok,t43095_ok]
  decide +kernel
def t20885 : CertTree := (.branch false t43088 [(1,t43089),(3,t43090),(8,t43091)])
theorem t20885_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,7,6,0,3] [] [] t20885 = true := by
  dsimp only [t20885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43088_ok,t43089_ok,t43090_ok,t43091_ok]
  decide +kernel
def t20884 : CertTree := (.conflictDup 2 4 4 6)
theorem t20884_ok : checkTreeNode 11 72 8 [1,0,2,7,4,5,0,6,0,3] [] [] t20884 = true := by
  decide +kernel
def t20883 : CertTree := (.conflictDup 1 3 4 6)
theorem t20883_ok : checkTreeNode 11 72 8 [1,7,2,0,4,5,0,6,0,3] [] [] t20883 = true := by
  decide +kernel
def t20882 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20882_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,0,6,0,3] [7] [] t20882 = true := by
  decide +kernel
def t20881 : CertTree := (.branch false t43084 [(1,t43085),(3,t43086),(7,t43087)])
theorem t20881_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,6,0,7,3] [] [] t20881 = true := by
  dsimp only [t20881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43084_ok,t43085_ok,t43086_ok,t43087_ok]
  decide +kernel
def t20880 : CertTree := (.branch false t43080 [(1,t43081),(3,t43082),(8,t43083)])
theorem t20880_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,6,7,0,3] [] [] t20880 = true := by
  dsimp only [t20880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43080_ok,t43081_ok,t43082_ok,t43083_ok]
  decide +kernel
def t20879 : CertTree := (.conflictDup 3 5 5 7)
theorem t20879_ok : checkTreeNode 11 72 8 [1,0,2,7,4,5,6,0,0,3] [] [] t20879 = true := by
  decide +kernel
def t20878 : CertTree := (.conflictDup 1 3 4 6)
theorem t20878_ok : checkTreeNode 11 72 8 [1,7,2,0,4,5,6,0,0,3] [] [] t20878 = true := by
  decide +kernel
def t20877 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20877_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,6,0,0,3] [7] [] t20877 = true := by
  decide +kernel
def t20876 : CertTree := (.advance 0 3 t43079)
theorem t20876_ok : checkTreeNode 11 72 8 [1,5,2,0,4,0,0,0,0,3] [] [] t20876 = true := by
  dsimp only [t20876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43079_ok]
  decide +kernel
def t20851 : CertTree := (.advance 7 9 t43024)
theorem t20851_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,0,5,3,4] [] [] t20851 = true := by
  dsimp only [t20851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43024_ok]
  decide +kernel
def t20850 : CertTree := (.advance 7 9 t43023)
theorem t20850_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,0,5,3,4] [] [] t20850 = true := by
  dsimp only [t20850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43023_ok]
  decide +kernel
def t7708 : CertTree := (.branch false t20898 [(1,t20899),(3,t20900),(5,t20901),(7,t20902)])
theorem t7708_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,5,0,6,3] [] [] t7708 = true := by
  dsimp only [t7708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20898_ok,t20899_ok,t20900_ok,t20901_ok,t20902_ok]
  decide +kernel
def t7707 : CertTree := (.branch false t20893 [(1,t20894),(3,t20895),(5,t20896),(8,t20897)])
theorem t7707_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,5,6,0,3] [] [] t7707 = true := by
  dsimp only [t7707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20893_ok,t20894_ok,t20895_ok,t20896_ok,t20897_ok]
  decide +kernel
def t7706 : CertTree := (.branch false t20888 [(1,t20889),(3,t20890),(7,t20891),(8,t20892)])
theorem t7706_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,5,0,0,3] [] [] t7706 = true := by
  dsimp only [t7706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20888_ok,t20889_ok,t20890_ok,t20891_ok,t20892_ok]
  decide +kernel
def t7705 : CertTree := (.dual 16 [(1,p 0xaaa520e44831439881cc3162882),(1,p 0xaaa520e3c7314318818c3162882),(2,p 0x2a4210)] [])
theorem t7705_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,5,0,0,3] [] [] t7705 = true := by
  decide +kernel
def t7704 : CertTree := (.advance 0 2 t20887)
theorem t7704_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,5,0,0,3] [] [] t7704 = true := by
  dsimp only [t7704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20887_ok]
  decide +kernel
def t7703 : CertTree := (.dual 9998 [(217,p 0x1554a41c990628f1883162882),(1087,p 0x1554a41c88e628d1483122082),(435,p 0xa90840f18c50e1882)] [])
theorem t7703_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,5,0,0,3] [6] [] t7703 = true := by
  decide +kernel
def t7702 : CertTree := (.conflictDup 4 6 8 10)
theorem t7702_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,0,6,3] [] [] t7702 = true := by
  decide +kernel
def t7701 : CertTree := (.branch false t20882 [(1,t20883),(3,t20884),(6,t20885),(8,t20886)])
theorem t7701_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,6,0,3] [] [] t7701 = true := by
  dsimp only [t7701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20882_ok,t20883_ok,t20884_ok,t20885_ok,t20886_ok]
  decide +kernel
def t7700 : CertTree := (.branch false t20877 [(1,t20878),(3,t20879),(7,t20880),(8,t20881)])
theorem t7700_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,6,0,0,3] [] [] t7700 = true := by
  dsimp only [t7700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20877_ok,t20878_ok,t20879_ok,t20880_ok,t20881_ok]
  decide +kernel
def t7699 : CertTree := (.dual 10005 [(556,p 0x55554a39851ca1ce41a3082),(555,p 0x2aa9e39cc1ce50e1882),(556,p 0x1554f1ce60e1882)] [])
theorem t7699_ok : checkTreeNode 11 72 7 [1,0,2,6,4,5,0,0,0,3] [] [] t7699 = true := by
  decide +kernel
def t7698 : CertTree := (.conflictDup 0 3 4 6)
theorem t7698_ok : checkTreeNode 11 72 7 [1,6,2,0,4,5,0,0,0,3] [] [] t7698 = true := by
  decide +kernel
def t7697 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t7697_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,0,0,3] [6] [] t7697 = true := by
  decide +kernel
def t7696 : CertTree := (.advance 1 3 t20876)
theorem t7696_ok : checkTreeNode 11 72 7 [1,5,2,0,4,0,0,0,0,3] [] [] t7696 = true := by
  dsimp only [t7696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20876_ok]
  decide +kernel
def t7691 : CertTree := (.dual 10002 [(192,p 0x1544b1483122082),(289,p 0x1544b14830e1882),(192,p 0x1534b14830e1882),(1539,p 0xf34b14830e1882),(192,p 0xf2c910830e1882)] [])
theorem t7691_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,6,5,3,4] [] [] t7691 = true := by
  decide +kernel
def t7690 : CertTree := (.advance 8 10 t20851)
theorem t7690_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,0,5,3,4] [] [] t7690 = true := by
  dsimp only [t7690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20851_ok]
  decide +kernel
def t7689 : CertTree := (.advance 8 10 t20850)
theorem t7689_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,0,5,3,4] [] [] t7689 = true := by
  dsimp only [t7689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20850_ok]
  decide +kernel
def t7688 : CertTree := (.conflictDup 2 4 7 9)
theorem t7688_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,0,5,3,4] [] [] t7688 = true := by
  decide +kernel
def t7687 : CertTree := (.conflictDup 0 2 8 10)
theorem t7687_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,0,5,3,4] [] [] t7687 = true := by
  decide +kernel
def t7686 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7686_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,0,5,3,4] [6] [] t7686 = true := by
  decide +kernel
def t2225 : CertTree := (.branch false t7703 [(1,t7704),(3,t7705),(5,t7706),(7,t7707),(8,t7708)])
theorem t2225_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,5,0,0,3] [] [] t2225 = true := by
  dsimp only [t2225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7703_ok,t7704_ok,t7705_ok,t7706_ok,t7707_ok,t7708_ok]
  decide +kernel
def t2224 : CertTree := (.branch false t7697 [(1,t7698),(3,t7699),(6,t7700),(7,t7701),(8,t7702)])
theorem t2224_ok : checkTreeNode 11 72 6 [1,0,2,0,4,5,0,0,0,3] [] [] t2224 = true := by
  dsimp only [t2224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7697_ok,t7698_ok,t7699_ok,t7700_ok,t7701_ok,t7702_ok]
  decide +kernel
def t2223 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t2223_ok : checkTreeNode 11 72 6 [1,0,2,5,4,0,0,0,0,3] [] [] t2223 = true := by
  decide +kernel
def t2222 : CertTree := (.advance 0 2 t7696)
theorem t2222_ok : checkTreeNode 11 72 6 [1,5,2,0,4,0,0,0,0,3] [] [] t2222 = true := by
  dsimp only [t2222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7696_ok]
  decide +kernel
def t2221 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t2221_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,0,0,3] [5] [] t2221 = true := by
  decide +kernel
def t2213 : CertTree := (.branch false t7686 [(1,t7687),(3,t7688),(4,t7689),(5,t7690),(6,t7691)])
theorem t2213_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,5,3,4] [] [] t2213 = true := by
  dsimp only [t2213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7686_ok,t7687_ok,t7688_ok,t7689_ok,t7690_ok,t7691_ok]
  decide +kernel
end Pure11L72
