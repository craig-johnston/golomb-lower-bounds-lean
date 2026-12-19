import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210085 : CertTree := (.conflictDup 1 3 8 10)
theorem t210085_ok : checkTreeNode 12 85 16 [6,1,15,10,4,8,9,11,13,3,2] [] [] t210085 = true := by
  decide +kernel
def t210084 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210084_ok : checkTreeNode 12 85 16 [6,1,0,10,4,8,9,11,13,3,2] [15] [] t210084 = true := by
  decide +kernel
def t210083 : CertTree := (.conflictDup 1 3 8 10)
theorem t210083_ok : checkTreeNode 12 85 16 [6,1,15,8,4,10,9,11,13,3,2] [] [] t210083 = true := by
  decide +kernel
def t210082 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210082_ok : checkTreeNode 12 85 16 [6,1,0,8,4,10,9,11,13,3,2] [15] [] t210082 = true := by
  decide +kernel
def t207641 : CertTree := (.conflictDup 0 3 8 10)
theorem t207641_ok : checkTreeNode 12 85 15 [6,1,10,0,4,9,12,8,14,3,2] [] [] t207641 = true := by
  decide +kernel
def t207640 : CertTree := (.conflictDup 1 5 5 8)
theorem t207640_ok : checkTreeNode 12 85 15 [6,1,10,14,4,9,12,8,0,3,2] [] [] t207640 = true := by
  decide +kernel
def t207639 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207639_ok : checkTreeNode 12 85 15 [6,1,10,0,4,9,12,8,0,3,2] [14] [] t207639 = true := by
  decide +kernel
def t207638 : CertTree := (.branch false t210084 [(2,t210085)])
theorem t207638_ok : checkTreeNode 12 85 15 [6,1,0,10,4,8,9,11,13,3,2] [] [] t207638 = true := by
  dsimp only [t207638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210084_ok,t210085_ok]
  decide +kernel
def t207637 : CertTree := (.branch false t210082 [(2,t210083)])
theorem t207637_ok : checkTreeNode 12 85 15 [6,1,0,8,4,10,9,11,13,3,2] [] [] t207637 = true := by
  dsimp only [t207637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210082_ok,t210083_ok]
  decide +kernel
def t200812 : CertTree := (.conflictDup 0 3 8 11)
theorem t200812_ok : checkTreeNode 12 85 14 [6,1,11,0,4,10,9,8,13,3,2] [] [] t200812 = true := by
  decide +kernel
def t200811 : CertTree := (.conflictDup 3 5 6 8)
theorem t200811_ok : checkTreeNode 12 85 14 [6,1,11,13,4,10,9,8,0,3,2] [] [] t200811 = true := by
  decide +kernel
def t200810 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200810_ok : checkTreeNode 12 85 14 [6,1,11,0,4,10,9,8,0,3,2] [13] [] t200810 = true := by
  decide +kernel
def t200809 : CertTree := (.branch false t207639 [(3,t207640),(8,t207641)])
theorem t200809_ok : checkTreeNode 12 85 14 [6,1,10,0,4,9,12,8,0,3,2] [] [] t200809 = true := by
  dsimp only [t200809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207639_ok,t207640_ok,t207641_ok]
  decide +kernel
def t200808 : CertTree := (.conflictDup 0 3 8 10)
theorem t200808_ok : checkTreeNode 12 85 14 [6,1,9,0,4,11,12,8,13,3,2] [] [] t200808 = true := by
  decide +kernel
def t200807 : CertTree := (.conflictDup 1 4 5 7)
theorem t200807_ok : checkTreeNode 12 85 14 [6,1,9,13,4,11,12,8,0,3,2] [] [] t200807 = true := by
  decide +kernel
def t200806 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200806_ok : checkTreeNode 12 85 14 [6,1,9,0,4,11,12,8,0,3,2] [13] [] t200806 = true := by
  decide +kernel
def t200805 : CertTree := (.conflictDup 5 7 8 11)
theorem t200805_ok : checkTreeNode 12 85 14 [6,1,0,11,4,8,10,9,13,3,2] [] [] t200805 = true := by
  decide +kernel
def t200804 : CertTree := (.conflictDup 0 4 4 8)
theorem t200804_ok : checkTreeNode 12 85 14 [6,1,13,11,4,8,10,9,0,3,2] [] [] t200804 = true := by
  decide +kernel
def t200803 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200803_ok : checkTreeNode 12 85 14 [6,1,0,11,4,8,10,9,0,3,2] [13] [] t200803 = true := by
  decide +kernel
def t200802 : CertTree := (.conflictDup 3 6 7 9)
theorem t200802_ok : checkTreeNode 12 85 14 [6,1,0,10,4,8,11,9,13,3,2] [] [] t200802 = true := by
  decide +kernel
def t200801 : CertTree := (.conflictDup 0 3 6 8)
theorem t200801_ok : checkTreeNode 12 85 14 [6,1,13,10,4,8,11,9,0,3,2] [] [] t200801 = true := by
  decide +kernel
def t200800 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200800_ok : checkTreeNode 12 85 14 [6,1,0,10,4,8,11,9,0,3,2] [13] [] t200800 = true := by
  decide +kernel
def t200799 : CertTree := (.conflictDup 3 6 7 9)
theorem t200799_ok : checkTreeNode 12 85 14 [6,1,0,11,4,8,9,10,13,3,2] [] [] t200799 = true := by
  decide +kernel
def t200798 : CertTree := (.conflictDup 0 4 4 8)
theorem t200798_ok : checkTreeNode 12 85 14 [6,1,13,11,4,8,9,10,0,3,2] [] [] t200798 = true := by
  decide +kernel
def t200797 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200797_ok : checkTreeNode 12 85 14 [6,1,0,11,4,8,9,10,0,3,2] [13] [] t200797 = true := by
  decide +kernel
def t200796 : CertTree := (.advance 3 5 t207638)
theorem t200796_ok : checkTreeNode 12 85 14 [6,1,0,10,4,8,9,11,13,3,2] [] [] t200796 = true := by
  dsimp only [t200796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207638_ok]
  decide +kernel
def t200795 : CertTree := (.conflictDup 0 3 6 8)
theorem t200795_ok : checkTreeNode 12 85 14 [6,1,13,10,4,8,9,11,0,3,2] [] [] t200795 = true := by
  decide +kernel
def t200794 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200794_ok : checkTreeNode 12 85 14 [6,1,0,10,4,8,9,11,0,3,2] [13] [] t200794 = true := by
  decide +kernel
def t200793 : CertTree := (.conflictDup 4 7 7 10)
theorem t200793_ok : checkTreeNode 12 85 14 [6,1,0,8,4,10,11,9,13,3,2] [] [] t200793 = true := by
  decide +kernel
def t200792 : CertTree := (.conflictDup 0 3 6 8)
theorem t200792_ok : checkTreeNode 12 85 14 [6,1,13,8,4,10,11,9,0,3,2] [] [] t200792 = true := by
  decide +kernel
def t200791 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200791_ok : checkTreeNode 12 85 14 [6,1,0,8,4,10,11,9,0,3,2] [13] [] t200791 = true := by
  decide +kernel
def t200790 : CertTree := (.advance 4 6 t207637)
theorem t200790_ok : checkTreeNode 12 85 14 [6,1,0,8,4,10,9,11,13,3,2] [] [] t200790 = true := by
  dsimp only [t200790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207637_ok]
  decide +kernel
def t200789 : CertTree := (.conflictDup 0 3 6 8)
theorem t200789_ok : checkTreeNode 12 85 14 [6,1,13,8,4,10,9,11,0,3,2] [] [] t200789 = true := by
  decide +kernel
def t200788 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200788_ok : checkTreeNode 12 85 14 [6,1,0,8,4,10,9,11,0,3,2] [13] [] t200788 = true := by
  decide +kernel
def t184852 : CertTree := (.conflictDup 6 8 8 11)
theorem t184852_ok : checkTreeNode 12 85 13 [6,1,0,11,4,10,9,8,12,3,2] [] [] t184852 = true := by
  decide +kernel
def t184851 : CertTree := (.conflictDup 2 5 5 8)
theorem t184851_ok : checkTreeNode 12 85 13 [6,1,12,11,4,10,9,8,0,3,2] [] [] t184851 = true := by
  decide +kernel
def t184850 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184850_ok : checkTreeNode 12 85 13 [6,1,0,11,4,10,9,8,0,3,2] [12] [] t184850 = true := by
  decide +kernel
def t184849 : CertTree := (.branch false t200810 [(3,t200811),(8,t200812)])
theorem t184849_ok : checkTreeNode 12 85 13 [6,1,11,0,4,10,9,8,0,3,2] [] [] t184849 = true := by
  dsimp only [t184849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200810_ok,t200811_ok,t200812_ok]
  decide +kernel
def t184848 : CertTree := (.conflictDup 3 5 8 10)
theorem t184848_ok : checkTreeNode 12 85 13 [6,1,0,11,4,9,10,8,12,3,2] [] [] t184848 = true := by
  decide +kernel
def t184847 : CertTree := (.conflictDup 2 5 5 8)
theorem t184847_ok : checkTreeNode 12 85 13 [6,1,12,11,4,9,10,8,0,3,2] [] [] t184847 = true := by
  decide +kernel
def t184846 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184846_ok : checkTreeNode 12 85 13 [6,1,0,11,4,9,10,8,0,3,2] [12] [] t184846 = true := by
  decide +kernel
def t184845 : CertTree := (.conflictDup 3 6 7 10)
theorem t184845_ok : checkTreeNode 12 85 13 [6,1,0,10,4,9,11,8,12,3,2] [] [] t184845 = true := by
  decide +kernel
def t184844 : CertTree := (.conflictDup 0 3 6 8)
theorem t184844_ok : checkTreeNode 12 85 13 [6,1,12,10,4,9,11,8,0,3,2] [] [] t184844 = true := by
  decide +kernel
def t184843 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184843_ok : checkTreeNode 12 85 13 [6,1,0,10,4,9,11,8,0,3,2] [12] [] t184843 = true := by
  decide +kernel
def t184842 : CertTree := (.conflictDup 0 3 8 11)
theorem t184842_ok : checkTreeNode 12 85 13 [6,1,10,0,4,9,0,8,12,3,2] [] [] t184842 = true := by
  decide +kernel
def t184841 : CertTree := (.advance 4 6 t200809)
theorem t184841_ok : checkTreeNode 12 85 13 [6,1,10,0,4,9,12,8,0,3,2] [] [] t184841 = true := by
  dsimp only [t184841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200809_ok]
  decide +kernel
def t184840 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t184840_ok : checkTreeNode 12 85 13 [6,1,10,12,4,9,0,8,0,3,2] [] [] t184840 = true := by
  decide +kernel
def t184839 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184839_ok : checkTreeNode 12 85 13 [6,1,10,0,4,9,0,8,0,3,2] [12] [] t184839 = true := by
  decide +kernel
def t184838 : CertTree := (.conflictDup 4 7 7 11)
theorem t184838_ok : checkTreeNode 12 85 13 [6,1,0,9,4,10,11,8,12,3,2] [] [] t184838 = true := by
  decide +kernel
def t184837 : CertTree := (.conflictDup 0 3 6 8)
theorem t184837_ok : checkTreeNode 12 85 13 [6,1,12,9,4,10,11,8,0,3,2] [] [] t184837 = true := by
  decide +kernel
def t184836 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184836_ok : checkTreeNode 12 85 13 [6,1,0,9,4,10,11,8,0,3,2] [12] [] t184836 = true := by
  decide +kernel
def t184835 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t184835_ok : checkTreeNode 12 85 13 [6,1,9,0,4,0,11,8,12,3,2] [] [] t184835 = true := by
  decide +kernel
def t184834 : CertTree := (.conflictDup 0 3 4 6)
theorem t184834_ok : checkTreeNode 12 85 13 [6,1,9,0,4,12,11,8,0,3,2] [] [] t184834 = true := by
  decide +kernel
def t184833 : CertTree := (.conflictDup 0 3 3 5)
theorem t184833_ok : checkTreeNode 12 85 13 [6,1,9,12,4,0,11,8,0,3,2] [] [] t184833 = true := by
  decide +kernel
def t184832 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184832_ok : checkTreeNode 12 85 13 [6,1,9,0,4,0,11,8,0,3,2] [12] [] t184832 = true := by
  decide +kernel
def t184831 : CertTree := (.conflictDup 4 6 8 10)
theorem t184831_ok : checkTreeNode 12 85 13 [6,1,9,0,4,11,0,8,12,3,2] [] [] t184831 = true := by
  decide +kernel
def t184830 : CertTree := (.branch false t200806 [(3,t200807),(8,t200808)])
theorem t184830_ok : checkTreeNode 12 85 13 [6,1,9,0,4,11,12,8,0,3,2] [] [] t184830 = true := by
  dsimp only [t184830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200806_ok,t200807_ok,t200808_ok]
  decide +kernel
def t184829 : CertTree := (.conflictDup 0 3 3 5)
theorem t184829_ok : checkTreeNode 12 85 13 [6,1,9,12,4,11,0,8,0,3,2] [] [] t184829 = true := by
  decide +kernel
def t184828 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184828_ok : checkTreeNode 12 85 13 [6,1,9,0,4,11,0,8,0,3,2] [12] [] t184828 = true := by
  decide +kernel
def t184827 : CertTree := (.conflictDup 6 8 8 11)
theorem t184827_ok : checkTreeNode 12 85 13 [6,1,0,11,4,10,8,9,12,3,2] [] [] t184827 = true := by
  decide +kernel
def t184826 : CertTree := (.conflictDup 2 5 5 8)
theorem t184826_ok : checkTreeNode 12 85 13 [6,1,12,11,4,10,8,9,0,3,2] [] [] t184826 = true := by
  decide +kernel
def t184825 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184825_ok : checkTreeNode 12 85 13 [6,1,0,11,4,10,8,9,0,3,2] [12] [] t184825 = true := by
  decide +kernel
def t184824 : CertTree := (.conflictDup 5 7 8 11)
theorem t184824_ok : checkTreeNode 12 85 13 [6,1,0,11,4,9,8,10,12,3,2] [] [] t184824 = true := by
  decide +kernel
def t184823 : CertTree := (.conflictDup 2 5 5 8)
theorem t184823_ok : checkTreeNode 12 85 13 [6,1,12,11,4,9,8,10,0,3,2] [] [] t184823 = true := by
  decide +kernel
def t184822 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184822_ok : checkTreeNode 12 85 13 [6,1,0,11,4,9,8,10,0,3,2] [12] [] t184822 = true := by
  decide +kernel
def t184821 : CertTree := (.conflictDup 5 7 8 11)
theorem t184821_ok : checkTreeNode 12 85 13 [6,1,0,10,4,9,8,11,12,3,2] [] [] t184821 = true := by
  decide +kernel
def t184820 : CertTree := (.conflictDup 0 3 6 8)
theorem t184820_ok : checkTreeNode 12 85 13 [6,1,12,10,4,9,8,11,0,3,2] [] [] t184820 = true := by
  decide +kernel
def t184819 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184819_ok : checkTreeNode 12 85 13 [6,1,0,10,4,9,8,11,0,3,2] [12] [] t184819 = true := by
  decide +kernel
def t184818 : CertTree := (.conflictDup 3 6 7 9)
theorem t184818_ok : checkTreeNode 12 85 13 [6,1,0,9,4,10,8,11,12,3,2] [] [] t184818 = true := by
  decide +kernel
def t184817 : CertTree := (.conflictDup 0 3 6 8)
theorem t184817_ok : checkTreeNode 12 85 13 [6,1,12,9,4,10,8,11,0,3,2] [] [] t184817 = true := by
  decide +kernel
def t184816 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184816_ok : checkTreeNode 12 85 13 [6,1,0,9,4,10,8,11,0,3,2] [12] [] t184816 = true := by
  decide +kernel
def t184815 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t184815_ok : checkTreeNode 12 85 13 [6,1,9,0,4,0,8,11,12,3,2] [] [] t184815 = true := by
  decide +kernel
def t184814 : CertTree := (.conflictDup 0 3 4 6)
theorem t184814_ok : checkTreeNode 12 85 13 [6,1,9,0,4,12,8,11,0,3,2] [] [] t184814 = true := by
  decide +kernel
def t184813 : CertTree := (.conflictDup 0 3 3 5)
theorem t184813_ok : checkTreeNode 12 85 13 [6,1,9,12,4,0,8,11,0,3,2] [] [] t184813 = true := by
  decide +kernel
def t184812 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184812_ok : checkTreeNode 12 85 13 [6,1,9,0,4,0,8,11,0,3,2] [12] [] t184812 = true := by
  decide +kernel
def t184811 : CertTree := (.branch false t200803 [(2,t200804),(8,t200805)])
theorem t184811_ok : checkTreeNode 12 85 13 [6,1,0,11,4,8,10,9,0,3,2] [] [] t184811 = true := by
  dsimp only [t184811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200803_ok,t200804_ok,t200805_ok]
  decide +kernel
def t184810 : CertTree := (.branch false t200800 [(2,t200801),(8,t200802)])
theorem t184810_ok : checkTreeNode 12 85 13 [6,1,0,10,4,8,11,9,0,3,2] [] [] t184810 = true := by
  dsimp only [t184810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200800_ok,t200801_ok,t200802_ok]
  decide +kernel
def t184809 : CertTree := (.branch false t200797 [(2,t200798),(8,t200799)])
theorem t184809_ok : checkTreeNode 12 85 13 [6,1,0,11,4,8,9,10,0,3,2] [] [] t184809 = true := by
  dsimp only [t184809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200797_ok,t200798_ok,t200799_ok]
  decide +kernel
def t184808 : CertTree := (.branch false t200794 [(2,t200795),(8,t200796)])
theorem t184808_ok : checkTreeNode 12 85 13 [6,1,0,10,4,8,9,11,0,3,2] [] [] t184808 = true := by
  dsimp only [t184808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200794_ok,t200795_ok,t200796_ok]
  decide +kernel
def t184807 : CertTree := (.branch false t200791 [(2,t200792),(8,t200793)])
theorem t184807_ok : checkTreeNode 12 85 13 [6,1,0,8,4,10,11,9,0,3,2] [] [] t184807 = true := by
  dsimp only [t184807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200791_ok,t200792_ok,t200793_ok]
  decide +kernel
def t184806 : CertTree := (.branch false t200788 [(2,t200789),(8,t200790)])
theorem t184806_ok : checkTreeNode 12 85 13 [6,1,0,8,4,10,9,11,0,3,2] [] [] t184806 = true := by
  dsimp only [t184806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200788_ok,t200789_ok,t200790_ok]
  decide +kernel
def t155539 : CertTree := (.conflictDup 4 6 8 10)
theorem t155539_ok : checkTreeNode 12 85 12 [6,1,0,0,4,10,9,8,11,3,2] [] [] t155539 = true := by
  decide +kernel
def t155538 : CertTree := (.branch false t184850 [(2,t184851),(8,t184852)])
theorem t155538_ok : checkTreeNode 12 85 12 [6,1,0,11,4,10,9,8,0,3,2] [] [] t155538 = true := by
  dsimp only [t155538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184850_ok,t184851_ok,t184852_ok]
  decide +kernel
def t155537 : CertTree := (.advance 1 3 t184849)
theorem t155537_ok : checkTreeNode 12 85 12 [6,1,11,0,4,10,9,8,0,3,2] [] [] t155537 = true := by
  dsimp only [t155537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184849_ok]
  decide +kernel
def t155536 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155536_ok : checkTreeNode 12 85 12 [6,1,0,0,4,10,9,8,0,3,2] [11] [] t155536 = true := by
  decide +kernel
def t155535 : CertTree := (.conflictDup 5 7 7 9)
theorem t155535_ok : checkTreeNode 12 85 12 [6,1,0,0,4,9,10,8,11,3,2] [] [] t155535 = true := by
  decide +kernel
def t155534 : CertTree := (.branch false t184846 [(2,t184847),(8,t184848)])
theorem t155534_ok : checkTreeNode 12 85 12 [6,1,0,11,4,9,10,8,0,3,2] [] [] t155534 = true := by
  dsimp only [t155534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184846_ok,t184847_ok,t184848_ok]
  decide +kernel
def t155533 : CertTree := (.conflictDup 0 3 6 8)
theorem t155533_ok : checkTreeNode 12 85 12 [6,1,11,0,4,9,10,8,0,3,2] [] [] t155533 = true := by
  decide +kernel
def t155532 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155532_ok : checkTreeNode 12 85 12 [6,1,0,0,4,9,10,8,0,3,2] [11] [] t155532 = true := by
  decide +kernel
def t155531 : CertTree := (.conflictDup 3 5 8 10)
theorem t155531_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,0,8,11,3,2] [] [] t155531 = true := by
  decide +kernel
def t155530 : CertTree := (.branch false t184843 [(2,t184844),(8,t184845)])
theorem t155530_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,11,8,0,3,2] [] [] t155530 = true := by
  dsimp only [t155530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184843_ok,t184844_ok,t184845_ok]
  decide +kernel
def t155529 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155529_ok : checkTreeNode 12 85 12 [6,1,11,10,4,9,0,8,0,3,2] [] [] t155529 = true := by
  decide +kernel
def t155528 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155528_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,0,8,0,3,2] [11] [] t155528 = true := by
  decide +kernel
def t155527 : CertTree := (.branch false t184839 [(3,t184840),(6,t184841),(8,t184842)])
theorem t155527_ok : checkTreeNode 12 85 12 [6,1,10,0,4,9,0,8,0,3,2] [] [] t155527 = true := by
  dsimp only [t155527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184839_ok,t184840_ok,t184841_ok,t184842_ok]
  decide +kernel
def t155526 : CertTree := (.conflictDup 4 6 8 10)
theorem t155526_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,0,8,11,3,2] [] [] t155526 = true := by
  decide +kernel
def t155525 : CertTree := (.branch false t184836 [(2,t184837),(8,t184838)])
theorem t155525_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,11,8,0,3,2] [] [] t155525 = true := by
  dsimp only [t155525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184836_ok,t184837_ok,t184838_ok]
  decide +kernel
def t155524 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155524_ok : checkTreeNode 12 85 12 [6,1,11,9,4,10,0,8,0,3,2] [] [] t155524 = true := by
  decide +kernel
def t155523 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155523_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,0,8,0,3,2] [11] [] t155523 = true := by
  decide +kernel
def t155522 : CertTree := (.conflictDup 0 3 8 11)
theorem t155522_ok : checkTreeNode 12 85 12 [6,1,9,0,4,0,0,8,11,3,2] [] [] t155522 = true := by
  decide +kernel
def t155521 : CertTree := (.branch false t184832 [(3,t184833),(5,t184834),(8,t184835)])
theorem t155521_ok : checkTreeNode 12 85 12 [6,1,9,0,4,0,11,8,0,3,2] [] [] t155521 = true := by
  dsimp only [t155521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184832_ok,t184833_ok,t184834_ok,t184835_ok]
  decide +kernel
def t155520 : CertTree := (.branch false t184828 [(3,t184829),(6,t184830),(8,t184831)])
theorem t155520_ok : checkTreeNode 12 85 12 [6,1,9,0,4,11,0,8,0,3,2] [] [] t155520 = true := by
  dsimp only [t155520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184828_ok,t184829_ok,t184830_ok,t184831_ok]
  decide +kernel
def t155519 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t155519_ok : checkTreeNode 12 85 12 [6,1,9,11,4,0,0,8,0,3,2] [] [] t155519 = true := by
  decide +kernel
def t155518 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t155518_ok : checkTreeNode 12 85 12 [6,1,9,0,4,0,0,8,0,3,2] [11] [] t155518 = true := by
  decide +kernel
def t155517 : CertTree := (.conflictDup 4 6 8 10)
theorem t155517_ok : checkTreeNode 12 85 12 [6,1,0,0,4,10,8,9,11,3,2] [] [] t155517 = true := by
  decide +kernel
def t155516 : CertTree := (.branch false t184825 [(2,t184826),(8,t184827)])
theorem t155516_ok : checkTreeNode 12 85 12 [6,1,0,11,4,10,8,9,0,3,2] [] [] t155516 = true := by
  dsimp only [t155516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184825_ok,t184826_ok,t184827_ok]
  decide +kernel
def t155515 : CertTree := (.conflictDup 0 3 5 7)
theorem t155515_ok : checkTreeNode 12 85 12 [6,1,11,0,4,10,8,9,0,3,2] [] [] t155515 = true := by
  decide +kernel
def t155514 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155514_ok : checkTreeNode 12 85 12 [6,1,0,0,4,10,8,9,0,3,2] [11] [] t155514 = true := by
  decide +kernel
def t155513 : CertTree := (.conflictDup 4 7 7 9)
theorem t155513_ok : checkTreeNode 12 85 12 [6,1,0,0,4,9,8,10,11,3,2] [] [] t155513 = true := by
  decide +kernel
def t155512 : CertTree := (.branch false t184822 [(2,t184823),(8,t184824)])
theorem t155512_ok : checkTreeNode 12 85 12 [6,1,0,11,4,9,8,10,0,3,2] [] [] t155512 = true := by
  dsimp only [t155512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184822_ok,t184823_ok,t184824_ok]
  decide +kernel
def t155511 : CertTree := (.conflictDup 0 3 6 8)
theorem t155511_ok : checkTreeNode 12 85 12 [6,1,11,0,4,9,8,10,0,3,2] [] [] t155511 = true := by
  decide +kernel
def t155510 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155510_ok : checkTreeNode 12 85 12 [6,1,0,0,4,9,8,10,0,3,2] [11] [] t155510 = true := by
  decide +kernel
def t155509 : CertTree := (.conflictDup 3 5 8 10)
theorem t155509_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,8,0,11,3,2] [] [] t155509 = true := by
  decide +kernel
def t155508 : CertTree := (.branch false t184819 [(2,t184820),(8,t184821)])
theorem t155508_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,8,11,0,3,2] [] [] t155508 = true := by
  dsimp only [t155508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184819_ok,t184820_ok,t184821_ok]
  decide +kernel
def t155507 : CertTree := (.conflictDup 2 4 4 7)
theorem t155507_ok : checkTreeNode 12 85 12 [6,1,11,10,4,9,8,0,0,3,2] [] [] t155507 = true := by
  decide +kernel
def t155506 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155506_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,8,0,0,3,2] [11] [] t155506 = true := by
  decide +kernel
def t155505 : CertTree := (.conflictDup 4 6 8 10)
theorem t155505_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,8,0,11,3,2] [] [] t155505 = true := by
  decide +kernel
def t155504 : CertTree := (.branch false t184816 [(2,t184817),(8,t184818)])
theorem t155504_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,8,11,0,3,2] [] [] t155504 = true := by
  dsimp only [t155504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184816_ok,t184817_ok,t184818_ok]
  decide +kernel
def t155503 : CertTree := (.conflictDup 0 3 5 7)
theorem t155503_ok : checkTreeNode 12 85 12 [6,1,11,9,4,10,8,0,0,3,2] [] [] t155503 = true := by
  decide +kernel
def t155502 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155502_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,8,0,0,3,2] [11] [] t155502 = true := by
  decide +kernel
def t155501 : CertTree := (.conflictDup 0 3 8 11)
theorem t155501_ok : checkTreeNode 12 85 12 [6,1,9,0,4,0,8,0,11,3,2] [] [] t155501 = true := by
  decide +kernel
def t155500 : CertTree := (.branch false t184812 [(3,t184813),(5,t184814),(8,t184815)])
theorem t155500_ok : checkTreeNode 12 85 12 [6,1,9,0,4,0,8,11,0,3,2] [] [] t155500 = true := by
  dsimp only [t155500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184812_ok,t184813_ok,t184814_ok,t184815_ok]
  decide +kernel
def t155499 : CertTree := (.dual 10000 [(1667,p 0xba2420e2c420c2104),(1666,p 0x1744841c2908)] [])
theorem t155499_ok : checkTreeNode 12 85 12 [6,1,9,0,4,11,8,0,0,3,2] [] [] t155499 = true := by
  decide +kernel
def t155498 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t155498_ok : checkTreeNode 12 85 12 [6,1,9,11,4,0,8,0,0,3,2] [] [] t155498 = true := by
  decide +kernel
def t155497 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t155497_ok : checkTreeNode 12 85 12 [6,1,9,0,4,0,8,0,0,3,2] [11] [] t155497 = true := by
  decide +kernel
def t155496 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t155496_ok : checkTreeNode 12 85 12 [6,1,0,0,4,8,10,9,11,3,2] [] [] t155496 = true := by
  decide +kernel
def t155495 : CertTree := (.advance 4 6 t184811)
theorem t155495_ok : checkTreeNode 12 85 12 [6,1,0,11,4,8,10,9,0,3,2] [] [] t155495 = true := by
  dsimp only [t155495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184811_ok]
  decide +kernel
def t155494 : CertTree := (.conflictDup 0 3 5 7)
theorem t155494_ok : checkTreeNode 12 85 12 [6,1,11,0,4,8,10,9,0,3,2] [] [] t155494 = true := by
  decide +kernel
def t155493 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155493_ok : checkTreeNode 12 85 12 [6,1,0,0,4,8,10,9,0,3,2] [11] [] t155493 = true := by
  decide +kernel
def t155492 : CertTree := (.conflictDup 3 5 8 10)
theorem t155492_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,0,9,11,3,2] [] [] t155492 = true := by
  decide +kernel
def t155491 : CertTree := (.advance 4 6 t184810)
theorem t155491_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,11,9,0,3,2] [] [] t155491 = true := by
  dsimp only [t155491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184810_ok]
  decide +kernel
def t155490 : CertTree := (.conflictDup 1 3 4 6)
theorem t155490_ok : checkTreeNode 12 85 12 [6,1,11,10,4,8,0,9,0,3,2] [] [] t155490 = true := by
  decide +kernel
def t155489 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155489_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,0,9,0,3,2] [11] [] t155489 = true := by
  decide +kernel
def t155488 : CertTree := (.conflictDup 4 7 7 9)
theorem t155488_ok : checkTreeNode 12 85 12 [6,1,0,0,4,8,9,10,11,3,2] [] [] t155488 = true := by
  decide +kernel
def t155487 : CertTree := (.advance 4 6 t184809)
theorem t155487_ok : checkTreeNode 12 85 12 [6,1,0,11,4,8,9,10,0,3,2] [] [] t155487 = true := by
  dsimp only [t155487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184809_ok]
  decide +kernel
def t155486 : CertTree := (.conflictDup 1 3 4 6)
theorem t155486_ok : checkTreeNode 12 85 12 [6,1,11,0,4,8,9,10,0,3,2] [] [] t155486 = true := by
  decide +kernel
def t155485 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155485_ok : checkTreeNode 12 85 12 [6,1,0,0,4,8,9,10,0,3,2] [11] [] t155485 = true := by
  decide +kernel
def t155484 : CertTree := (.conflictDup 3 5 8 10)
theorem t155484_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,9,0,11,3,2] [] [] t155484 = true := by
  decide +kernel
def t155483 : CertTree := (.advance 4 6 t184808)
theorem t155483_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,9,11,0,3,2] [] [] t155483 = true := by
  dsimp only [t155483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184808_ok]
  decide +kernel
def t155482 : CertTree := (.conflictDup 2 4 4 7)
theorem t155482_ok : checkTreeNode 12 85 12 [6,1,11,10,4,8,9,0,0,3,2] [] [] t155482 = true := by
  decide +kernel
def t155481 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155481_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,9,0,0,3,2] [11] [] t155481 = true := by
  decide +kernel
def t155480 : CertTree := (.conflictDup 3 6 7 9)
theorem t155480_ok : checkTreeNode 12 85 12 [6,1,0,9,4,8,0,10,11,3,2] [] [] t155480 = true := by
  decide +kernel
def t155479 : CertTree := (.conflictDup 3 6 6 8)
theorem t155479_ok : checkTreeNode 12 85 12 [6,1,0,9,4,8,11,10,0,3,2] [] [] t155479 = true := by
  decide +kernel
def t155478 : CertTree := (.conflictDup 1 3 4 6)
theorem t155478_ok : checkTreeNode 12 85 12 [6,1,11,9,4,8,0,10,0,3,2] [] [] t155478 = true := by
  decide +kernel
def t155477 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155477_ok : checkTreeNode 12 85 12 [6,1,0,9,4,8,0,10,0,3,2] [11] [] t155477 = true := by
  decide +kernel
def t155476 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t155476_ok : checkTreeNode 12 85 12 [6,1,0,9,4,8,10,0,11,3,2] [] [] t155476 = true := by
  decide +kernel
def t155475 : CertTree := (.conflictDup 3 6 6 8)
theorem t155475_ok : checkTreeNode 12 85 12 [6,1,0,9,4,8,10,11,0,3,2] [] [] t155475 = true := by
  decide +kernel
def t155474 : CertTree := (.conflictDup 0 3 5 7)
theorem t155474_ok : checkTreeNode 12 85 12 [6,1,11,9,4,8,10,0,0,3,2] [] [] t155474 = true := by
  decide +kernel
def t155473 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155473_ok : checkTreeNode 12 85 12 [6,1,0,9,4,8,10,0,0,3,2] [11] [] t155473 = true := by
  decide +kernel
def t155472 : CertTree := (.conflictDup 4 6 8 10)
theorem t155472_ok : checkTreeNode 12 85 12 [6,1,0,8,4,10,0,9,11,3,2] [] [] t155472 = true := by
  decide +kernel
def t155471 : CertTree := (.advance 3 5 t184807)
theorem t155471_ok : checkTreeNode 12 85 12 [6,1,0,8,4,10,11,9,0,3,2] [] [] t155471 = true := by
  dsimp only [t155471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184807_ok]
  decide +kernel
def t155470 : CertTree := (.conflictDup 1 3 3 5)
theorem t155470_ok : checkTreeNode 12 85 12 [6,1,11,8,4,10,0,9,0,3,2] [] [] t155470 = true := by
  decide +kernel
def t155469 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155469_ok : checkTreeNode 12 85 12 [6,1,0,8,4,10,0,9,0,3,2] [11] [] t155469 = true := by
  decide +kernel
def t155468 : CertTree := (.conflictDup 4 6 8 10)
theorem t155468_ok : checkTreeNode 12 85 12 [6,1,0,8,4,10,9,0,11,3,2] [] [] t155468 = true := by
  decide +kernel
def t155467 : CertTree := (.advance 3 5 t184806)
theorem t155467_ok : checkTreeNode 12 85 12 [6,1,0,8,4,10,9,11,0,3,2] [] [] t155467 = true := by
  dsimp only [t155467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184806_ok]
  decide +kernel
def t155466 : CertTree := (.conflictDup 2 4 5 7)
theorem t155466_ok : checkTreeNode 12 85 12 [6,1,11,8,4,10,9,0,0,3,2] [] [] t155466 = true := by
  decide +kernel
def t155465 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155465_ok : checkTreeNode 12 85 12 [6,1,0,8,4,10,9,0,0,3,2] [11] [] t155465 = true := by
  decide +kernel
def t155464 : CertTree := (.conflictDup 3 6 7 9)
theorem t155464_ok : checkTreeNode 12 85 12 [6,1,0,8,4,9,0,10,11,3,2] [] [] t155464 = true := by
  decide +kernel
def t155463 : CertTree := (.conflictDup 3 6 6 8)
theorem t155463_ok : checkTreeNode 12 85 12 [6,1,0,8,4,9,11,10,0,3,2] [] [] t155463 = true := by
  decide +kernel
def t155462 : CertTree := (.conflictDup 1 3 3 5)
theorem t155462_ok : checkTreeNode 12 85 12 [6,1,11,8,4,9,0,10,0,3,2] [] [] t155462 = true := by
  decide +kernel
def t155461 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155461_ok : checkTreeNode 12 85 12 [6,1,0,8,4,9,0,10,0,3,2] [11] [] t155461 = true := by
  decide +kernel
def t155460 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t155460_ok : checkTreeNode 12 85 12 [6,1,0,8,4,9,10,0,11,3,2] [] [] t155460 = true := by
  decide +kernel
def t155459 : CertTree := (.conflictDup 3 6 6 8)
theorem t155459_ok : checkTreeNode 12 85 12 [6,1,0,8,4,9,10,11,0,3,2] [] [] t155459 = true := by
  decide +kernel
def t155458 : CertTree := (.conflictDup 2 4 5 7)
theorem t155458_ok : checkTreeNode 12 85 12 [6,1,11,8,4,9,10,0,0,3,2] [] [] t155458 = true := by
  decide +kernel
def t155457 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155457_ok : checkTreeNode 12 85 12 [6,1,0,8,4,9,10,0,0,3,2] [11] [] t155457 = true := by
  decide +kernel
def t115518 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t115518_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,9,8,10,3,2] [] [] t115518 = true := by
  decide +kernel
def t115517 : CertTree := (.branch false t155536 [(2,t155537),(3,t155538),(8,t155539)])
theorem t115517_ok : checkTreeNode 12 85 11 [6,1,0,0,4,10,9,8,0,3,2] [] [] t115517 = true := by
  dsimp only [t115517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155536_ok,t155537_ok,t155538_ok,t155539_ok]
  decide +kernel
def t115516 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115516_ok : checkTreeNode 12 85 11 [6,1,0,10,4,0,9,8,0,3,2] [] [] t115516 = true := by
  decide +kernel
def t115515 : CertTree := (.conflictDup 0 3 6 8)
theorem t115515_ok : checkTreeNode 12 85 11 [6,1,10,0,4,0,9,8,0,3,2] [] [] t115515 = true := by
  decide +kernel
def t115514 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t115514_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,9,8,0,3,2] [10] [] t115514 = true := by
  decide +kernel
def t115513 : CertTree := (.conflictDup 4 6 8 10)
theorem t115513_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,0,8,10,3,2] [] [] t115513 = true := by
  decide +kernel
def t115512 : CertTree := (.branch false t155532 [(2,t155533),(3,t155534),(8,t155535)])
theorem t115512_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,10,8,0,3,2] [] [] t115512 = true := by
  dsimp only [t115512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155532_ok,t155533_ok,t155534_ok,t155535_ok]
  decide +kernel
def t115511 : CertTree := (.branch false t155528 [(2,t155529),(6,t155530),(8,t155531)])
theorem t115511_ok : checkTreeNode 12 85 11 [6,1,0,10,4,9,0,8,0,3,2] [] [] t115511 = true := by
  dsimp only [t115511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155528_ok,t155529_ok,t155530_ok,t155531_ok]
  decide +kernel
def t115510 : CertTree := (.advance 1 3 t155527)
theorem t115510_ok : checkTreeNode 12 85 11 [6,1,10,0,4,9,0,8,0,3,2] [] [] t115510 = true := by
  dsimp only [t115510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155527_ok]
  decide +kernel
def t115509 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115509_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,0,8,0,3,2] [10] [] t115509 = true := by
  decide +kernel
def t115508 : CertTree := (.conflictDup 3 5 8 10)
theorem t115508_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,0,8,10,3,2] [] [] t115508 = true := by
  decide +kernel
def t115507 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115507_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,10,8,0,3,2] [] [] t115507 = true := by
  decide +kernel
def t115506 : CertTree := (.branch false t155523 [(2,t155524),(6,t155525),(8,t155526)])
theorem t115506_ok : checkTreeNode 12 85 11 [6,1,0,9,4,10,0,8,0,3,2] [] [] t115506 = true := by
  dsimp only [t115506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155523_ok,t155524_ok,t155525_ok,t155526_ok]
  decide +kernel
def t115505 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t115505_ok : checkTreeNode 12 85 11 [6,1,10,9,4,0,0,8,0,3,2] [] [] t115505 = true := by
  decide +kernel
def t115504 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115504_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,0,8,0,3,2] [10] [] t115504 = true := by
  decide +kernel
def t115503 : CertTree := (.branch false t155518 [(3,t155519),(5,t155520),(6,t155521),(8,t155522)])
theorem t115503_ok : checkTreeNode 12 85 11 [6,1,9,0,4,0,0,8,0,3,2] [] [] t115503 = true := by
  dsimp only [t115503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155518_ok,t155519_ok,t155520_ok,t155521_ok,t155522_ok]
  decide +kernel
def t115502 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t115502_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,8,10,9,3,2] [] [] t115502 = true := by
  decide +kernel
def t115501 : CertTree := (.conflictDup 4 6 8 11)
theorem t115501_ok : checkTreeNode 12 85 11 [6,1,0,0,4,10,8,0,9,3,2] [] [] t115501 = true := by
  decide +kernel
def t115500 : CertTree := (.conflictDup 3 5 8 11)
theorem t115500_ok : checkTreeNode 12 85 11 [6,1,0,10,4,0,8,0,9,3,2] [] [] t115500 = true := by
  decide +kernel
def t115499 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t115499_ok : checkTreeNode 12 85 11 [6,1,10,0,4,0,8,0,9,3,2] [] [] t115499 = true := by
  decide +kernel
def t115498 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t115498_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,8,0,9,3,2] [10] [] t115498 = true := by
  decide +kernel
def t115497 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t115497_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,8,9,10,3,2] [] [] t115497 = true := by
  decide +kernel
def t115496 : CertTree := (.branch false t155514 [(2,t155515),(3,t155516),(8,t155517)])
theorem t115496_ok : checkTreeNode 12 85 11 [6,1,0,0,4,10,8,9,0,3,2] [] [] t115496 = true := by
  dsimp only [t115496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155514_ok,t155515_ok,t155516_ok,t155517_ok]
  decide +kernel
def t115495 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115495_ok : checkTreeNode 12 85 11 [6,1,0,10,4,0,8,9,0,3,2] [] [] t115495 = true := by
  decide +kernel
def t115494 : CertTree := (.conflictDup 0 3 6 8)
theorem t115494_ok : checkTreeNode 12 85 11 [6,1,10,0,4,0,8,9,0,3,2] [] [] t115494 = true := by
  decide +kernel
def t115493 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t115493_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,8,9,0,3,2] [10] [] t115493 = true := by
  decide +kernel
def t115492 : CertTree := (.conflictDup 4 6 8 10)
theorem t115492_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,8,0,10,3,2] [] [] t115492 = true := by
  decide +kernel
def t115491 : CertTree := (.branch false t155510 [(2,t155511),(3,t155512),(8,t155513)])
theorem t115491_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,8,10,0,3,2] [] [] t115491 = true := by
  dsimp only [t115491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155510_ok,t155511_ok,t155512_ok,t155513_ok]
  decide +kernel
def t115490 : CertTree := (.branch false t155506 [(2,t155507),(7,t155508),(8,t155509)])
theorem t115490_ok : checkTreeNode 12 85 11 [6,1,0,10,4,9,8,0,0,3,2] [] [] t115490 = true := by
  dsimp only [t115490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155506_ok,t155507_ok,t155508_ok,t155509_ok]
  decide +kernel
def t115489 : CertTree := (.conflictDup 0 3 5 7)
theorem t115489_ok : checkTreeNode 12 85 11 [6,1,10,0,4,9,8,0,0,3,2] [] [] t115489 = true := by
  decide +kernel
def t115488 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t115488_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,8,0,0,3,2] [10] [] t115488 = true := by
  decide +kernel
def t115487 : CertTree := (.conflictDup 3 5 8 10)
theorem t115487_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,8,0,10,3,2] [] [] t115487 = true := by
  decide +kernel
def t115486 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115486_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,8,10,0,3,2] [] [] t115486 = true := by
  decide +kernel
def t115485 : CertTree := (.branch false t155502 [(2,t155503),(7,t155504),(8,t155505)])
theorem t115485_ok : checkTreeNode 12 85 11 [6,1,0,9,4,10,8,0,0,3,2] [] [] t115485 = true := by
  dsimp only [t115485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155502_ok,t155503_ok,t155504_ok,t155505_ok]
  decide +kernel
def t115484 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t115484_ok : checkTreeNode 12 85 11 [6,1,10,9,4,0,8,0,0,3,2] [] [] t115484 = true := by
  decide +kernel
def t115483 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115483_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,8,0,0,3,2] [10] [] t115483 = true := by
  decide +kernel
def t115482 : CertTree := (.branch false t155497 [(3,t155498),(5,t155499),(7,t155500),(8,t155501)])
theorem t115482_ok : checkTreeNode 12 85 11 [6,1,9,0,4,0,8,0,0,3,2] [] [] t115482 = true := by
  dsimp only [t115482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155497_ok,t155498_ok,t155499_ok,t155500_ok,t155501_ok]
  decide +kernel
def t115481 : CertTree := (.dual 5 [(1,p 0x88e730b1c318818c2),(1,p 0x739c58e18c4),(1,p 0x739c2108)] [])
theorem t115481_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,0,9,10,3,2] [] [] t115481 = true := by
  decide +kernel
def t115480 : CertTree := (.branch false t155493 [(2,t155494),(3,t155495),(8,t155496)])
theorem t115480_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,10,9,0,3,2] [] [] t115480 = true := by
  dsimp only [t115480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155493_ok,t155494_ok,t155495_ok,t155496_ok]
  decide +kernel
def t115479 : CertTree := (.branch false t155489 [(2,t155490),(6,t155491),(8,t155492)])
theorem t115479_ok : checkTreeNode 12 85 11 [6,1,0,10,4,8,0,9,0,3,2] [] [] t115479 = true := by
  dsimp only [t115479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155489_ok,t155490_ok,t155491_ok,t155492_ok]
  decide +kernel
def t115478 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t115478_ok : checkTreeNode 12 85 11 [6,1,10,0,4,8,0,9,0,3,2] [] [] t115478 = true := by
  decide +kernel
def t115477 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115477_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,0,9,0,3,2] [10] [] t115477 = true := by
  decide +kernel
def t115476 : CertTree := (.dual 2 [(1,p 0x842048e18c4),(1,p 0x84202108)] [])
theorem t115476_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,9,0,10,3,2] [] [] t115476 = true := by
  decide +kernel
def t115475 : CertTree := (.branch false t155485 [(2,t155486),(3,t155487),(8,t155488)])
theorem t115475_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,9,10,0,3,2] [] [] t115475 = true := by
  dsimp only [t115475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155485_ok,t155486_ok,t155487_ok,t155488_ok]
  decide +kernel
def t115474 : CertTree := (.branch false t155481 [(2,t155482),(7,t155483),(8,t155484)])
theorem t115474_ok : checkTreeNode 12 85 11 [6,1,0,10,4,8,9,0,0,3,2] [] [] t115474 = true := by
  dsimp only [t115474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155481_ok,t155482_ok,t155483_ok,t155484_ok]
  decide +kernel
def t115473 : CertTree := (.conflictDup 0 3 5 7)
theorem t115473_ok : checkTreeNode 12 85 11 [6,1,10,0,4,8,9,0,0,3,2] [] [] t115473 = true := by
  decide +kernel
def t115472 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t115472_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,9,0,0,3,2] [10] [] t115472 = true := by
  decide +kernel
def t115471 : CertTree := (.conflictDup 3 5 8 10)
theorem t115471_ok : checkTreeNode 12 85 11 [6,1,0,9,4,8,0,0,10,3,2] [] [] t115471 = true := by
  decide +kernel
def t115470 : CertTree := (.branch false t155477 [(2,t155478),(6,t155479),(8,t155480)])
theorem t115470_ok : checkTreeNode 12 85 11 [6,1,0,9,4,8,0,10,0,3,2] [] [] t115470 = true := by
  dsimp only [t115470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155477_ok,t155478_ok,t155479_ok,t155480_ok]
  decide +kernel
def t115469 : CertTree := (.branch false t155473 [(2,t155474),(7,t155475),(8,t155476)])
theorem t115469_ok : checkTreeNode 12 85 11 [6,1,0,9,4,8,10,0,0,3,2] [] [] t115469 = true := by
  dsimp only [t115469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155473_ok,t155474_ok,t155475_ok,t155476_ok]
  decide +kernel
def t115468 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t115468_ok : checkTreeNode 12 85 11 [6,1,10,9,4,8,0,0,0,3,2] [] [] t115468 = true := by
  decide +kernel
def t115467 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t115467_ok : checkTreeNode 12 85 11 [6,1,0,9,4,8,0,0,0,3,2] [10] [] t115467 = true := by
  decide +kernel
def t115466 : CertTree := (.dual 8 [(1,p 0x133c731431882c518820c2),(3,p 0x1e318c)] [])
theorem t115466_ok : checkTreeNode 12 85 11 [6,1,0,8,4,0,0,9,10,3,2] [] [] t115466 = true := by
  decide +kernel
def t115465 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115465_ok : checkTreeNode 12 85 11 [6,1,0,8,4,0,10,9,0,3,2] [] [] t115465 = true := by
  decide +kernel
def t115464 : CertTree := (.branch false t155469 [(2,t155470),(6,t155471),(8,t155472)])
theorem t115464_ok : checkTreeNode 12 85 11 [6,1,0,8,4,10,0,9,0,3,2] [] [] t115464 = true := by
  dsimp only [t115464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155469_ok,t155470_ok,t155471_ok,t155472_ok]
  decide +kernel
def t115463 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t115463_ok : checkTreeNode 12 85 11 [6,1,10,8,4,0,0,9,0,3,2] [] [] t115463 = true := by
  decide +kernel
def t115462 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115462_ok : checkTreeNode 12 85 11 [6,1,0,8,4,0,0,9,0,3,2] [10] [] t115462 = true := by
  decide +kernel
def t115461 : CertTree := (.dual 9999 [(769,p 0x2e5a0e44831439882c518828c2),(1539,p 0x10840d18c50e18c4),(769,p 0x8420318c)] [])
theorem t115461_ok : checkTreeNode 12 85 11 [6,1,0,8,4,0,9,0,10,3,2] [] [] t115461 = true := by
  decide +kernel
def t115460 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115460_ok : checkTreeNode 12 85 11 [6,1,0,8,4,0,9,10,0,3,2] [] [] t115460 = true := by
  decide +kernel
def t115459 : CertTree := (.branch false t155465 [(2,t155466),(7,t155467),(8,t155468)])
theorem t115459_ok : checkTreeNode 12 85 11 [6,1,0,8,4,10,9,0,0,3,2] [] [] t115459 = true := by
  dsimp only [t115459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155465_ok,t155466_ok,t155467_ok,t155468_ok]
  decide +kernel
def t115458 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t115458_ok : checkTreeNode 12 85 11 [6,1,10,8,4,0,9,0,0,3,2] [] [] t115458 = true := by
  decide +kernel
def t115457 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115457_ok : checkTreeNode 12 85 11 [6,1,0,8,4,0,9,0,0,3,2] [10] [] t115457 = true := by
  decide +kernel
def t115456 : CertTree := (.conflictDup 4 6 8 10)
theorem t115456_ok : checkTreeNode 12 85 11 [6,1,0,8,4,9,0,0,10,3,2] [] [] t115456 = true := by
  decide +kernel
def t115455 : CertTree := (.branch false t155461 [(2,t155462),(6,t155463),(8,t155464)])
theorem t115455_ok : checkTreeNode 12 85 11 [6,1,0,8,4,9,0,10,0,3,2] [] [] t115455 = true := by
  dsimp only [t115455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155461_ok,t155462_ok,t155463_ok,t155464_ok]
  decide +kernel
def t115454 : CertTree := (.branch false t155457 [(2,t155458),(7,t155459),(8,t155460)])
theorem t115454_ok : checkTreeNode 12 85 11 [6,1,0,8,4,9,10,0,0,3,2] [] [] t115454 = true := by
  dsimp only [t115454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155457_ok,t155458_ok,t155459_ok,t155460_ok]
  decide +kernel
def t115453 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t115453_ok : checkTreeNode 12 85 11 [6,1,10,8,4,9,0,0,0,3,2] [] [] t115453 = true := by
  decide +kernel
def t115452 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t115452_ok : checkTreeNode 12 85 11 [6,1,0,8,4,9,0,0,0,3,2] [10] [] t115452 = true := by
  decide +kernel
def t76259 : CertTree := (.dual 33 [(2,p 0x2e890628f2c518828c2),(1,p 0x2278e628d1c318818c2),(2,p 0x2278c628b1c318818c2),(3,p 0xf34631458e18c4)] [])
theorem t76259_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,0,8,9,3,2] [] [] t76259 = true := by
  decide +kernel
def t76258 : CertTree := (.branch false t115514 [(2,t115515),(3,t115516),(5,t115517),(8,t115518)])
theorem t76258_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,9,8,0,3,2] [] [] t76258 = true := by
  dsimp only [t76258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115514_ok,t115515_ok,t115516_ok,t115517_ok,t115518_ok]
  decide +kernel
def t76257 : CertTree := (.branch false t115509 [(2,t115510),(3,t115511),(6,t115512),(8,t115513)])
theorem t76257_ok : checkTreeNode 12 85 10 [6,1,0,0,4,9,0,8,0,3,2] [] [] t76257 = true := by
  dsimp only [t76257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115509_ok,t115510_ok,t115511_ok,t115512_ok,t115513_ok]
  decide +kernel
def t76256 : CertTree := (.branch false t115504 [(2,t115505),(5,t115506),(6,t115507),(8,t115508)])
theorem t76256_ok : checkTreeNode 12 85 10 [6,1,0,9,4,0,0,8,0,3,2] [] [] t76256 = true := by
  dsimp only [t76256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115504_ok,t115505_ok,t115506_ok,t115507_ok,t115508_ok]
  decide +kernel
def t76255 : CertTree := (.advance 1 3 t115503)
theorem t76255_ok : checkTreeNode 12 85 10 [6,1,9,0,4,0,0,8,0,3,2] [] [] t76255 = true := by
  dsimp only [t76255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115503_ok]
  decide +kernel
def t76254 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t76254_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,0,8,0,3,2] [9] [] t76254 = true := by
  decide +kernel
def t76253 : CertTree := (.branch false t115498 [(2,t115499),(3,t115500),(5,t115501),(7,t115502)])
theorem t76253_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,8,0,9,3,2] [] [] t76253 = true := by
  dsimp only [t76253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115498_ok,t115499_ok,t115500_ok,t115501_ok,t115502_ok]
  decide +kernel
def t76252 : CertTree := (.branch false t115493 [(2,t115494),(3,t115495),(5,t115496),(8,t115497)])
theorem t76252_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,8,9,0,3,2] [] [] t76252 = true := by
  dsimp only [t76252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115493_ok,t115494_ok,t115495_ok,t115496_ok,t115497_ok]
  decide +kernel
def t76251 : CertTree := (.branch false t115488 [(2,t115489),(3,t115490),(7,t115491),(8,t115492)])
theorem t76251_ok : checkTreeNode 12 85 10 [6,1,0,0,4,9,8,0,0,3,2] [] [] t76251 = true := by
  dsimp only [t76251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115488_ok,t115489_ok,t115490_ok,t115491_ok,t115492_ok]
  decide +kernel
def t76250 : CertTree := (.branch false t115483 [(2,t115484),(5,t115485),(7,t115486),(8,t115487)])
theorem t76250_ok : checkTreeNode 12 85 10 [6,1,0,9,4,0,8,0,0,3,2] [] [] t76250 = true := by
  dsimp only [t76250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115483_ok,t115484_ok,t115485_ok,t115486_ok,t115487_ok]
  decide +kernel
def t76249 : CertTree := (.advance 1 3 t115482)
theorem t76249_ok : checkTreeNode 12 85 10 [6,1,9,0,4,0,8,0,0,3,2] [] [] t76249 = true := by
  dsimp only [t76249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115482_ok]
  decide +kernel
def t76248 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t76248_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,8,0,0,3,2] [9] [] t76248 = true := by
  decide +kernel
def t76247 : CertTree := (.conflictDup 4 6 8 10)
theorem t76247_ok : checkTreeNode 12 85 10 [6,1,0,0,4,8,0,0,9,3,2] [] [] t76247 = true := by
  decide +kernel
def t76246 : CertTree := (.branch false t115477 [(2,t115478),(3,t115479),(6,t115480),(8,t115481)])
theorem t76246_ok : checkTreeNode 12 85 10 [6,1,0,0,4,8,0,9,0,3,2] [] [] t76246 = true := by
  dsimp only [t76246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115477_ok,t115478_ok,t115479_ok,t115480_ok,t115481_ok]
  decide +kernel
def t76245 : CertTree := (.branch false t115472 [(2,t115473),(3,t115474),(7,t115475),(8,t115476)])
theorem t76245_ok : checkTreeNode 12 85 10 [6,1,0,0,4,8,9,0,0,3,2] [] [] t76245 = true := by
  dsimp only [t76245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115472_ok,t115473_ok,t115474_ok,t115475_ok,t115476_ok]
  decide +kernel
def t76244 : CertTree := (.branch false t115467 [(2,t115468),(6,t115469),(7,t115470),(8,t115471)])
theorem t76244_ok : checkTreeNode 12 85 10 [6,1,0,9,4,8,0,0,0,3,2] [] [] t76244 = true := by
  dsimp only [t76244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115467_ok,t115468_ok,t115469_ok,t115470_ok,t115471_ok]
  decide +kernel
def t76243 : CertTree := (.dual 10000 [(3333,p 0x1744739c2108),(6667,p 0x44739c2108)] [])
theorem t76243_ok : checkTreeNode 12 85 10 [6,1,9,0,4,8,0,0,0,3,2] [] [] t76243 = true := by
  decide +kernel
def t76242 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t76242_ok : checkTreeNode 12 85 10 [6,1,0,0,4,8,0,0,0,3,2] [9] [] t76242 = true := by
  decide +kernel
def t76241 : CertTree := (.conflictDup 3 5 8 10)
theorem t76241_ok : checkTreeNode 12 85 10 [6,1,0,8,4,0,0,0,9,3,2] [] [] t76241 = true := by
  decide +kernel
def t76240 : CertTree := (.branch false t115462 [(2,t115463),(5,t115464),(6,t115465),(8,t115466)])
theorem t76240_ok : checkTreeNode 12 85 10 [6,1,0,8,4,0,0,9,0,3,2] [] [] t76240 = true := by
  dsimp only [t76240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115462_ok,t115463_ok,t115464_ok,t115465_ok,t115466_ok]
  decide +kernel
def t76239 : CertTree := (.branch false t115457 [(2,t115458),(5,t115459),(7,t115460),(8,t115461)])
theorem t76239_ok : checkTreeNode 12 85 10 [6,1,0,8,4,0,9,0,0,3,2] [] [] t76239 = true := by
  dsimp only [t76239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115457_ok,t115458_ok,t115459_ok,t115460_ok,t115461_ok]
  decide +kernel
def t76238 : CertTree := (.branch false t115452 [(2,t115453),(6,t115454),(7,t115455),(8,t115456)])
theorem t76238_ok : checkTreeNode 12 85 10 [6,1,0,8,4,9,0,0,0,3,2] [] [] t76238 = true := by
  dsimp only [t76238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115452_ok,t115453_ok,t115454_ok,t115455_ok,t115456_ok]
  decide +kernel
def t76237 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t76237_ok : checkTreeNode 12 85 10 [6,1,9,8,4,0,0,0,0,3,2] [] [] t76237 = true := by
  decide +kernel
def t76236 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t76236_ok : checkTreeNode 12 85 10 [6,1,0,8,4,0,0,0,0,3,2] [9] [] t76236 = true := by
  decide +kernel
def t41137 : CertTree := (.dual 4 [(1,p 0x4d134631458e18c4),(1,p 0x44f34631458e18c4)] [])
theorem t41137_ok : checkTreeNode 12 85 9 [6,1,0,0,4,0,0,0,8,3,2] [] [] t41137 = true := by
  decide +kernel
def t41136 : CertTree := (.branch false t76254 [(2,t76255),(3,t76256),(5,t76257),(6,t76258),(8,t76259)])
theorem t41136_ok : checkTreeNode 12 85 9 [6,1,0,0,4,0,0,8,0,3,2] [] [] t41136 = true := by
  dsimp only [t41136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76254_ok,t76255_ok,t76256_ok,t76257_ok,t76258_ok,t76259_ok]
  decide +kernel
def t41135 : CertTree := (.branch false t76248 [(2,t76249),(3,t76250),(5,t76251),(7,t76252),(8,t76253)])
theorem t41135_ok : checkTreeNode 12 85 9 [6,1,0,0,4,0,8,0,0,3,2] [] [] t41135 = true := by
  dsimp only [t41135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76248_ok,t76249_ok,t76250_ok,t76251_ok,t76252_ok,t76253_ok]
  decide +kernel
def t41134 : CertTree := (.branch false t76242 [(2,t76243),(3,t76244),(6,t76245),(7,t76246),(8,t76247)])
theorem t41134_ok : checkTreeNode 12 85 9 [6,1,0,0,4,8,0,0,0,3,2] [] [] t41134 = true := by
  dsimp only [t41134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76242_ok,t76243_ok,t76244_ok,t76245_ok,t76246_ok,t76247_ok]
  decide +kernel
def t41133 : CertTree := (.branch false t76236 [(2,t76237),(5,t76238),(6,t76239),(7,t76240),(8,t76241)])
theorem t41133_ok : checkTreeNode 12 85 9 [6,1,0,8,4,0,0,0,0,3,2] [] [] t41133 = true := by
  dsimp only [t41133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76236_ok,t76237_ok,t76238_ok,t76239_ok,t76240_ok,t76241_ok]
  decide +kernel
def t41132 : CertTree := (.dual 2 [(1,p 0x1544f3463142908),(1,p 0x2239ce)] [])
theorem t41132_ok : checkTreeNode 12 85 9 [6,1,8,0,4,0,0,0,0,3,2] [] [] t41132 = true := by
  decide +kernel
def t41131 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t41131_ok : checkTreeNode 12 85 9 [6,1,0,0,4,0,0,0,0,3,2] [8] [] t41131 = true := by
  decide +kernel
def t20203 : CertTree := (.branch false t41131 [(2,t41132),(3,t41133),(5,t41134),(6,t41135),(7,t41136),(8,t41137)])
theorem t20203_ok : checkTreeNode 12 85 8 [6,1,0,0,4,0,0,0,0,3,2] [] [] t20203 = true := by
  dsimp only [t20203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41131_ok,t41132_ok,t41133_ok,t41134_ok,t41135_ok,t41136_ok,t41137_ok]
  decide +kernel
def t9182 : CertTree := (.dual 9999 [(568,p 0x2ebae990628731068a310b),(227,p 0x2eba688e628731058a3109),(114,p 0x2eba278e628731058a3109),(227,p 0x2eba278e62863105883109),(228,p 0x2e89e68c6285),(227,p 0x2278c6305),(227,p 0x78c6305)] [])
theorem t9182_ok : checkTreeNode 12 85 7 [0,1,0,6,4,0,0,0,0,3,2] [] [] t9182 = true := by
  decide +kernel
def t9181 : CertTree := (.dual 9999 [(128,p 0x2ebae890628f18830c410b),(769,p 0x2eba278e628b14830a4107),(385,p 0x2eaa278e628b14830a4107),(769,p 0x5d144f18c50a4207),(1795,p 0x2278c6305)] [])
theorem t9181_ok : checkTreeNode 12 85 7 [0,1,6,0,4,0,0,0,0,3,2] [] [] t9181 = true := by
  decide +kernel
def t9180 : CertTree := (.advance 0 2 t20203)
theorem t9180_ok : checkTreeNode 12 85 7 [6,1,0,0,4,0,0,0,0,3,2] [] [] t9180 = true := by
  dsimp only [t9180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20203_ok]
  decide +kernel
end Pure12L85
