import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210981 : CertTree := (.conflictDup 5 8 8 10)
theorem t210981_ok : checkTreeNode 12 85 18 [1,9,6,14,13,8,4,7,17,2,3] [] [] t210981 = true := by
  decide +kernel
def t210980 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210980_ok : checkTreeNode 12 85 18 [1,9,6,14,13,8,4,7,0,2,3] [17] [] t210980 = true := by
  decide +kernel
def t210421 : CertTree := (.branch false t210980 [(8,t210981)])
theorem t210421_ok : checkTreeNode 12 85 17 [1,9,6,14,13,8,4,7,0,2,3] [] [] t210421 = true := by
  dsimp only [t210421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210980_ok,t210981_ok]
  decide +kernel
def t208898 : CertTree := (.conflictDup 2 5 7 11)
theorem t208898_ok : checkTreeNode 12 85 16 [1,10,6,13,8,14,4,15,7,2,3] [] [] t208898 = true := by
  decide +kernel
def t208897 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208897_ok : checkTreeNode 12 85 16 [1,10,6,13,8,14,4,0,7,2,3] [15] [] t208897 = true := by
  decide +kernel
def t208896 : CertTree := (.advance 0 3 t210421)
theorem t208896_ok : checkTreeNode 12 85 16 [1,9,6,14,13,8,4,7,0,2,3] [] [] t208896 = true := by
  dsimp only [t208896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210421_ok]
  decide +kernel
def t203899 : CertTree := (.conflictDup 3 5 7 9)
theorem t203899_ok : checkTreeNode 12 85 15 [1,10,6,13,8,0,4,14,7,2,3] [] [] t203899 = true := by
  decide +kernel
def t203898 : CertTree := (.branch false t208897 [(7,t208898)])
theorem t203898_ok : checkTreeNode 12 85 15 [1,10,6,13,8,14,4,0,7,2,3] [] [] t203898 = true := by
  dsimp only [t203898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208897_ok,t208898_ok]
  decide +kernel
def t203897 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203897_ok : checkTreeNode 12 85 15 [1,10,6,13,8,0,4,0,7,2,3] [14] [] t203897 = true := by
  decide +kernel
def t203896 : CertTree := (.conflictDup 5 8 8 11)
theorem t203896_ok : checkTreeNode 12 85 15 [1,9,6,0,13,8,4,7,14,2,3] [] [] t203896 = true := by
  decide +kernel
def t203895 : CertTree := (.advance 1 3 t208896)
theorem t203895_ok : checkTreeNode 12 85 15 [1,9,6,14,13,8,4,7,0,2,3] [] [] t203895 = true := by
  dsimp only [t203895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208896_ok]
  decide +kernel
def t203894 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203894_ok : checkTreeNode 12 85 15 [1,9,6,0,13,8,4,7,0,2,3] [14] [] t203894 = true := by
  decide +kernel
def t203893 : CertTree := (.conflictDup 0 3 8 10)
theorem t203893_ok : checkTreeNode 12 85 15 [1,9,6,12,8,13,4,7,14,2,3] [] [] t203893 = true := by
  decide +kernel
def t203892 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203892_ok : checkTreeNode 12 85 15 [1,9,6,12,8,13,4,7,0,2,3] [14] [] t203892 = true := by
  decide +kernel
def t203891 : CertTree := (.conflictDup 2 5 7 11)
theorem t203891_ok : checkTreeNode 12 85 15 [1,0,6,12,9,7,4,14,8,2,3] [] [] t203891 = true := by
  decide +kernel
def t203890 : CertTree := (.conflictDup 1 3 4 7)
theorem t203890_ok : checkTreeNode 12 85 15 [1,14,6,12,9,7,4,0,8,2,3] [] [] t203890 = true := by
  decide +kernel
def t203889 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t203889_ok : checkTreeNode 12 85 15 [1,0,6,12,9,7,4,0,8,2,3] [14] [] t203889 = true := by
  decide +kernel
def t203888 : CertTree := (.conflictDup 2 5 7 11)
theorem t203888_ok : checkTreeNode 12 85 15 [1,0,6,9,12,7,4,14,8,2,3] [] [] t203888 = true := by
  decide +kernel
def t203887 : CertTree := (.conflictDup 0 3 3 5)
theorem t203887_ok : checkTreeNode 12 85 15 [1,14,6,9,12,7,4,0,8,2,3] [] [] t203887 = true := by
  decide +kernel
def t203886 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t203886_ok : checkTreeNode 12 85 15 [1,0,6,9,12,7,4,0,8,2,3] [14] [] t203886 = true := by
  decide +kernel
def t203885 : CertTree := (.conflictDup 5 8 8 11)
theorem t203885_ok : checkTreeNode 12 85 15 [1,9,6,0,13,7,4,8,14,2,3] [] [] t203885 = true := by
  decide +kernel
def t203884 : CertTree := (.conflictDup 2 4 4 6)
theorem t203884_ok : checkTreeNode 12 85 15 [1,9,6,14,13,7,4,8,0,2,3] [] [] t203884 = true := by
  decide +kernel
def t203883 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203883_ok : checkTreeNode 12 85 15 [1,9,6,0,13,7,4,8,0,2,3] [14] [] t203883 = true := by
  decide +kernel
def t203882 : CertTree := (.conflictDup 0 4 7 11)
theorem t203882_ok : checkTreeNode 12 85 15 [1,11,6,9,7,0,4,14,8,2,3] [] [] t203882 = true := by
  decide +kernel
def t203881 : CertTree := (.conflictDup 0 3 5 7)
theorem t203881_ok : checkTreeNode 12 85 15 [1,11,6,9,7,14,4,0,8,2,3] [] [] t203881 = true := by
  decide +kernel
def t203880 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203880_ok : checkTreeNode 12 85 15 [1,11,6,9,7,0,4,0,8,2,3] [14] [] t203880 = true := by
  decide +kernel
def t203879 : CertTree := (.conflictDup 4 7 8 11)
theorem t203879_ok : checkTreeNode 12 85 15 [1,10,6,0,7,8,4,9,14,2,3] [] [] t203879 = true := by
  decide +kernel
def t203878 : CertTree := (.conflictDup 3 5 5 8)
theorem t203878_ok : checkTreeNode 12 85 15 [1,10,6,14,7,8,4,9,0,2,3] [] [] t203878 = true := by
  decide +kernel
def t203877 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203877_ok : checkTreeNode 12 85 15 [1,10,6,0,7,8,4,9,0,2,3] [14] [] t203877 = true := by
  decide +kernel
def t191819 : CertTree := (.conflictDup 2 5 7 11)
theorem t191819_ok : checkTreeNode 12 85 14 [1,0,6,11,8,10,4,13,7,2,3] [] [] t191819 = true := by
  decide +kernel
def t191818 : CertTree := (.conflictDup 0 2 5 7)
theorem t191818_ok : checkTreeNode 12 85 14 [1,13,6,11,8,10,4,0,7,2,3] [] [] t191818 = true := by
  decide +kernel
def t191817 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191817_ok : checkTreeNode 12 85 14 [1,0,6,11,8,10,4,0,7,2,3] [13] [] t191817 = true := by
  decide +kernel
def t191816 : CertTree := (.conflictDup 3 6 6 11)
theorem t191816_ok : checkTreeNode 12 85 14 [1,0,6,10,8,11,4,13,7,2,3] [] [] t191816 = true := by
  decide +kernel
def t191815 : CertTree := (.conflictDup 1 3 4 6)
theorem t191815_ok : checkTreeNode 12 85 14 [1,13,6,10,8,11,4,0,7,2,3] [] [] t191815 = true := by
  decide +kernel
def t191814 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191814_ok : checkTreeNode 12 85 14 [1,0,6,10,8,11,4,0,7,2,3] [13] [] t191814 = true := by
  decide +kernel
def t191813 : CertTree := (.conflictDup 0 3 6 8)
theorem t191813_ok : checkTreeNode 12 85 14 [1,10,6,0,8,0,4,13,7,2,3] [] [] t191813 = true := by
  decide +kernel
def t191812 : CertTree := (.conflictDup 0 3 5 7)
theorem t191812_ok : checkTreeNode 12 85 14 [1,10,6,0,8,13,4,0,7,2,3] [] [] t191812 = true := by
  decide +kernel
def t191811 : CertTree := (.branch false t203897 [(5,t203898),(7,t203899)])
theorem t191811_ok : checkTreeNode 12 85 14 [1,10,6,13,8,0,4,0,7,2,3] [] [] t191811 = true := by
  dsimp only [t191811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203897_ok,t203898_ok,t203899_ok]
  decide +kernel
def t191810 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t191810_ok : checkTreeNode 12 85 14 [1,10,6,0,8,0,4,0,7,2,3] [13] [] t191810 = true := by
  decide +kernel
def t191809 : CertTree := (.conflictDup 4 7 7 11)
theorem t191809_ok : checkTreeNode 12 85 14 [1,0,6,8,10,11,4,13,7,2,3] [] [] t191809 = true := by
  decide +kernel
def t191808 : CertTree := (.conflictDup 0 2 2 4)
theorem t191808_ok : checkTreeNode 12 85 14 [1,13,6,8,10,11,4,0,7,2,3] [] [] t191808 = true := by
  decide +kernel
def t191807 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191807_ok : checkTreeNode 12 85 14 [1,0,6,8,10,11,4,0,7,2,3] [13] [] t191807 = true := by
  decide +kernel
def t191806 : CertTree := (.conflictDup 1 3 8 10)
theorem t191806_ok : checkTreeNode 12 85 14 [1,9,6,0,0,8,4,7,13,2,3] [] [] t191806 = true := by
  decide +kernel
def t191805 : CertTree := (.branch false t203894 [(3,t203895),(8,t203896)])
theorem t191805_ok : checkTreeNode 12 85 14 [1,9,6,0,13,8,4,7,0,2,3] [] [] t191805 = true := by
  dsimp only [t191805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203894_ok,t203895_ok,t203896_ok]
  decide +kernel
def t191804 : CertTree := (.conflictDup 2 4 5 8)
theorem t191804_ok : checkTreeNode 12 85 14 [1,9,6,13,0,8,4,7,0,2,3] [] [] t191804 = true := by
  decide +kernel
def t191803 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t191803_ok : checkTreeNode 12 85 14 [1,9,6,0,0,8,4,7,0,2,3] [13] [] t191803 = true := by
  decide +kernel
def t191802 : CertTree := (.conflictDup 2 4 8 11)
theorem t191802_ok : checkTreeNode 12 85 14 [1,9,6,12,8,0,4,7,13,2,3] [] [] t191802 = true := by
  decide +kernel
def t191801 : CertTree := (.branch false t203892 [(8,t203893)])
theorem t191801_ok : checkTreeNode 12 85 14 [1,9,6,12,8,13,4,7,0,2,3] [] [] t191801 = true := by
  dsimp only [t191801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203892_ok,t203893_ok]
  decide +kernel
def t191800 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191800_ok : checkTreeNode 12 85 14 [1,9,6,12,8,0,4,7,0,2,3] [13] [] t191800 = true := by
  decide +kernel
def t191799 : CertTree := (.conflictDup 1 3 8 10)
theorem t191799_ok : checkTreeNode 12 85 14 [1,9,6,8,12,0,4,7,13,2,3] [] [] t191799 = true := by
  decide +kernel
def t191798 : CertTree := (.conflictDup 0 4 5 8)
theorem t191798_ok : checkTreeNode 12 85 14 [1,9,6,8,12,13,4,7,0,2,3] [] [] t191798 = true := by
  decide +kernel
def t191797 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191797_ok : checkTreeNode 12 85 14 [1,9,6,8,12,0,4,7,0,2,3] [13] [] t191797 = true := by
  decide +kernel
def t191796 : CertTree := (.conflictDup 0 3 8 10)
theorem t191796_ok : checkTreeNode 12 85 14 [1,8,6,0,10,12,4,7,13,2,3] [] [] t191796 = true := by
  decide +kernel
def t191795 : CertTree := (.conflictDup 3 5 5 8)
theorem t191795_ok : checkTreeNode 12 85 14 [1,8,6,13,10,12,4,7,0,2,3] [] [] t191795 = true := by
  decide +kernel
def t191794 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191794_ok : checkTreeNode 12 85 14 [1,8,6,0,10,12,4,7,0,2,3] [13] [] t191794 = true := by
  decide +kernel
def t191793 : CertTree := (.conflictDup 2 4 8 11)
theorem t191793_ok : checkTreeNode 12 85 14 [1,8,6,12,10,0,4,7,13,2,3] [] [] t191793 = true := by
  decide +kernel
def t191792 : CertTree := (.conflictDup 0 4 4 7)
theorem t191792_ok : checkTreeNode 12 85 14 [1,8,6,12,10,13,4,7,0,2,3] [] [] t191792 = true := by
  decide +kernel
def t191791 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191791_ok : checkTreeNode 12 85 14 [1,8,6,12,10,0,4,7,0,2,3] [13] [] t191791 = true := by
  decide +kernel
def t191790 : CertTree := (.conflictDup 0 3 8 10)
theorem t191790_ok : checkTreeNode 12 85 14 [1,8,6,10,12,0,4,7,13,2,3] [] [] t191790 = true := by
  decide +kernel
def t191789 : CertTree := (.conflictDup 1 4 5 8)
theorem t191789_ok : checkTreeNode 12 85 14 [1,8,6,10,12,13,4,7,0,2,3] [] [] t191789 = true := by
  decide +kernel
def t191788 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191788_ok : checkTreeNode 12 85 14 [1,8,6,10,12,0,4,7,0,2,3] [13] [] t191788 = true := by
  decide +kernel
def t191787 : CertTree := (.branch false t203889 [(1,t203890),(7,t203891)])
theorem t191787_ok : checkTreeNode 12 85 14 [1,0,6,12,9,7,4,0,8,2,3] [] [] t191787 = true := by
  dsimp only [t191787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203889_ok,t203890_ok,t203891_ok]
  decide +kernel
def t191786 : CertTree := (.branch false t203886 [(1,t203887),(7,t203888)])
theorem t191786_ok : checkTreeNode 12 85 14 [1,0,6,9,12,7,4,0,8,2,3] [] [] t191786 = true := by
  dsimp only [t191786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203886_ok,t203887_ok,t203888_ok]
  decide +kernel
def t191785 : CertTree := (.conflictDup 1 3 8 10)
theorem t191785_ok : checkTreeNode 12 85 14 [1,9,6,0,0,7,4,8,13,2,3] [] [] t191785 = true := by
  decide +kernel
def t191784 : CertTree := (.branch false t203883 [(3,t203884),(8,t203885)])
theorem t191784_ok : checkTreeNode 12 85 14 [1,9,6,0,13,7,4,8,0,2,3] [] [] t191784 = true := by
  dsimp only [t191784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203883_ok,t203884_ok,t203885_ok]
  decide +kernel
def t191783 : CertTree := (.conflictDup 2 4 5 8)
theorem t191783_ok : checkTreeNode 12 85 14 [1,9,6,13,0,7,4,8,0,2,3] [] [] t191783 = true := by
  decide +kernel
def t191782 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t191782_ok : checkTreeNode 12 85 14 [1,9,6,0,0,7,4,8,0,2,3] [13] [] t191782 = true := by
  decide +kernel
def t191781 : CertTree := (.conflictDup 0 3 8 10)
theorem t191781_ok : checkTreeNode 12 85 14 [1,8,6,0,10,7,4,12,13,2,3] [] [] t191781 = true := by
  decide +kernel
def t191780 : CertTree := (.conflictDup 3 5 5 8)
theorem t191780_ok : checkTreeNode 12 85 14 [1,8,6,13,10,7,4,12,0,2,3] [] [] t191780 = true := by
  decide +kernel
def t191779 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191779_ok : checkTreeNode 12 85 14 [1,8,6,0,10,7,4,12,0,2,3] [13] [] t191779 = true := by
  decide +kernel
def t191778 : CertTree := (.conflictDup 2 4 8 11)
theorem t191778_ok : checkTreeNode 12 85 14 [1,8,6,12,10,7,4,0,13,2,3] [] [] t191778 = true := by
  decide +kernel
def t191777 : CertTree := (.conflictDup 4 6 6 8)
theorem t191777_ok : checkTreeNode 12 85 14 [1,8,6,12,10,7,4,13,0,2,3] [] [] t191777 = true := by
  decide +kernel
def t191776 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191776_ok : checkTreeNode 12 85 14 [1,8,6,12,10,7,4,0,0,2,3] [13] [] t191776 = true := by
  decide +kernel
def t191775 : CertTree := (.conflictDup 0 3 8 10)
theorem t191775_ok : checkTreeNode 12 85 14 [1,8,6,10,12,7,4,0,13,2,3] [] [] t191775 = true := by
  decide +kernel
def t191774 : CertTree := (.conflictDup 1 4 5 8)
theorem t191774_ok : checkTreeNode 12 85 14 [1,8,6,10,12,7,4,13,0,2,3] [] [] t191774 = true := by
  decide +kernel
def t191773 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191773_ok : checkTreeNode 12 85 14 [1,8,6,10,12,7,4,0,0,2,3] [13] [] t191773 = true := by
  decide +kernel
def t191772 : CertTree := (.branch false t203880 [(5,t203881),(7,t203882)])
theorem t191772_ok : checkTreeNode 12 85 14 [1,11,6,9,7,0,4,0,8,2,3] [] [] t191772 = true := by
  dsimp only [t191772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203880_ok,t203881_ok,t203882_ok]
  decide +kernel
def t191771 : CertTree := (.conflictDup 3 5 8 11)
theorem t191771_ok : checkTreeNode 12 85 14 [1,9,6,11,7,0,4,8,13,2,3] [] [] t191771 = true := by
  decide +kernel
def t191770 : CertTree := (.conflictDup 2 4 5 7)
theorem t191770_ok : checkTreeNode 12 85 14 [1,9,6,11,7,13,4,8,0,2,3] [] [] t191770 = true := by
  decide +kernel
def t191769 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191769_ok : checkTreeNode 12 85 14 [1,9,6,11,7,0,4,8,0,2,3] [13] [] t191769 = true := by
  decide +kernel
def t191768 : CertTree := (.branch false t203877 [(3,t203878),(8,t203879)])
theorem t191768_ok : checkTreeNode 12 85 14 [1,10,6,0,7,8,4,9,0,2,3] [] [] t191768 = true := by
  dsimp only [t191768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203877_ok,t203878_ok,t203879_ok]
  decide +kernel
def t167522 : CertTree := (.branch false t191817 [(1,t191818),(7,t191819)])
theorem t167522_ok : checkTreeNode 12 85 13 [1,0,6,11,8,10,4,0,7,2,3] [] [] t167522 = true := by
  dsimp only [t167522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191817_ok,t191818_ok,t191819_ok]
  decide +kernel
def t167521 : CertTree := (.branch false t191814 [(1,t191815),(7,t191816)])
theorem t167521_ok : checkTreeNode 12 85 13 [1,0,6,10,8,11,4,0,7,2,3] [] [] t167521 = true := by
  dsimp only [t167521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191814_ok,t191815_ok,t191816_ok]
  decide +kernel
def t167520 : CertTree := (.branch false t191810 [(3,t191811),(5,t191812),(7,t191813)])
theorem t167520_ok : checkTreeNode 12 85 13 [1,10,6,0,8,0,4,0,7,2,3] [] [] t167520 = true := by
  dsimp only [t167520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191810_ok,t191811_ok,t191812_ok,t191813_ok]
  decide +kernel
def t167519 : CertTree := (.branch false t191807 [(1,t191808),(7,t191809)])
theorem t167519_ok : checkTreeNode 12 85 13 [1,0,6,8,10,11,4,0,7,2,3] [] [] t167519 = true := by
  dsimp only [t167519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191807_ok,t191808_ok,t191809_ok]
  decide +kernel
def t167518 : CertTree := (.branch false t191803 [(3,t191804),(4,t191805),(8,t191806)])
theorem t167518_ok : checkTreeNode 12 85 13 [1,9,6,0,0,8,4,7,0,2,3] [] [] t167518 = true := by
  dsimp only [t167518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191803_ok,t191804_ok,t191805_ok,t191806_ok]
  decide +kernel
def t167517 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t167517_ok : checkTreeNode 12 85 13 [1,9,6,0,8,0,4,7,12,2,3] [] [] t167517 = true := by
  decide +kernel
def t167516 : CertTree := (.conflictDup 0 3 5 7)
theorem t167516_ok : checkTreeNode 12 85 13 [1,9,6,0,8,12,4,7,0,2,3] [] [] t167516 = true := by
  decide +kernel
def t167515 : CertTree := (.branch false t191800 [(5,t191801),(8,t191802)])
theorem t167515_ok : checkTreeNode 12 85 13 [1,9,6,12,8,0,4,7,0,2,3] [] [] t167515 = true := by
  dsimp only [t167515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191800_ok,t191801_ok,t191802_ok]
  decide +kernel
def t167514 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t167514_ok : checkTreeNode 12 85 13 [1,9,6,0,8,0,4,7,0,2,3] [12] [] t167514 = true := by
  decide +kernel
def t167513 : CertTree := (.conflictDup 2 4 8 10)
theorem t167513_ok : checkTreeNode 12 85 13 [1,9,6,8,0,0,4,7,12,2,3] [] [] t167513 = true := by
  decide +kernel
def t167512 : CertTree := (.conflictDup 1 4 5 8)
theorem t167512_ok : checkTreeNode 12 85 13 [1,9,6,8,0,12,4,7,0,2,3] [] [] t167512 = true := by
  decide +kernel
def t167511 : CertTree := (.branch false t191797 [(5,t191798),(8,t191799)])
theorem t167511_ok : checkTreeNode 12 85 13 [1,9,6,8,12,0,4,7,0,2,3] [] [] t167511 = true := by
  dsimp only [t167511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191797_ok,t191798_ok,t191799_ok]
  decide +kernel
def t167510 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t167510_ok : checkTreeNode 12 85 13 [1,9,6,8,0,0,4,7,0,2,3] [12] [] t167510 = true := by
  decide +kernel
def t167509 : CertTree := (.conflictDup 1 3 8 10)
theorem t167509_ok : checkTreeNode 12 85 13 [1,8,6,0,10,0,4,7,12,2,3] [] [] t167509 = true := by
  decide +kernel
def t167508 : CertTree := (.branch false t191794 [(3,t191795),(8,t191796)])
theorem t167508_ok : checkTreeNode 12 85 13 [1,8,6,0,10,12,4,7,0,2,3] [] [] t167508 = true := by
  dsimp only [t167508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191794_ok,t191795_ok,t191796_ok]
  decide +kernel
def t167507 : CertTree := (.branch false t191791 [(5,t191792),(8,t191793)])
theorem t167507_ok : checkTreeNode 12 85 13 [1,8,6,12,10,0,4,7,0,2,3] [] [] t167507 = true := by
  dsimp only [t167507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191791_ok,t191792_ok,t191793_ok]
  decide +kernel
def t167506 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t167506_ok : checkTreeNode 12 85 13 [1,8,6,0,10,0,4,7,0,2,3] [12] [] t167506 = true := by
  decide +kernel
def t167505 : CertTree := (.conflictDup 1 3 8 10)
theorem t167505_ok : checkTreeNode 12 85 13 [1,8,6,10,0,0,4,7,12,2,3] [] [] t167505 = true := by
  decide +kernel
def t167504 : CertTree := (.conflictDup 2 4 5 7)
theorem t167504_ok : checkTreeNode 12 85 13 [1,8,6,10,0,12,4,7,0,2,3] [] [] t167504 = true := by
  decide +kernel
def t167503 : CertTree := (.branch false t191788 [(5,t191789),(8,t191790)])
theorem t167503_ok : checkTreeNode 12 85 13 [1,8,6,10,12,0,4,7,0,2,3] [] [] t167503 = true := by
  dsimp only [t167503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191788_ok,t191789_ok,t191790_ok]
  decide +kernel
def t167502 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t167502_ok : checkTreeNode 12 85 13 [1,8,6,10,0,0,4,7,0,2,3] [12] [] t167502 = true := by
  decide +kernel
def t167501 : CertTree := (.conflictDup 4 7 7 9)
theorem t167501_ok : checkTreeNode 12 85 13 [1,0,6,0,9,7,4,12,8,2,3] [] [] t167501 = true := by
  decide +kernel
def t167500 : CertTree := (.advance 8 11 t191787)
theorem t167500_ok : checkTreeNode 12 85 13 [1,0,6,12,9,7,4,0,8,2,3] [] [] t167500 = true := by
  dsimp only [t167500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191787_ok]
  decide +kernel
def t167499 : CertTree := (.conflictDup 0 2 8 11)
theorem t167499_ok : checkTreeNode 12 85 13 [1,12,6,0,9,7,4,0,8,2,3] [] [] t167499 = true := by
  decide +kernel
def t167498 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t167498_ok : checkTreeNode 12 85 13 [1,0,6,0,9,7,4,0,8,2,3] [12] [] t167498 = true := by
  decide +kernel
def t167497 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t167497_ok : checkTreeNode 12 85 13 [1,0,6,9,0,7,4,12,8,2,3] [] [] t167497 = true := by
  decide +kernel
def t167496 : CertTree := (.advance 8 11 t191786)
theorem t167496_ok : checkTreeNode 12 85 13 [1,0,6,9,12,7,4,0,8,2,3] [] [] t167496 = true := by
  dsimp only [t167496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191786_ok]
  decide +kernel
def t167495 : CertTree := (.conflictDup 0 2 8 11)
theorem t167495_ok : checkTreeNode 12 85 13 [1,12,6,9,0,7,4,0,8,2,3] [] [] t167495 = true := by
  decide +kernel
def t167494 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t167494_ok : checkTreeNode 12 85 13 [1,0,6,9,0,7,4,0,8,2,3] [12] [] t167494 = true := by
  decide +kernel
def t167493 : CertTree := (.branch false t191782 [(3,t191783),(4,t191784),(8,t191785)])
theorem t167493_ok : checkTreeNode 12 85 13 [1,9,6,0,0,7,4,8,0,2,3] [] [] t167493 = true := by
  dsimp only [t167493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191782_ok,t191783_ok,t191784_ok,t191785_ok]
  decide +kernel
def t167492 : CertTree := (.conflictDup 2 4 8 10)
theorem t167492_ok : checkTreeNode 12 85 13 [1,9,6,8,0,7,4,0,12,2,3] [] [] t167492 = true := by
  decide +kernel
def t167491 : CertTree := (.conflictDup 0 3 6 8)
theorem t167491_ok : checkTreeNode 12 85 13 [1,9,6,8,0,7,4,12,0,2,3] [] [] t167491 = true := by
  decide +kernel
def t167490 : CertTree := (.conflictDup 1 4 4 7)
theorem t167490_ok : checkTreeNode 12 85 13 [1,9,6,8,12,7,4,0,0,2,3] [] [] t167490 = true := by
  decide +kernel
def t167489 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167489_ok : checkTreeNode 12 85 13 [1,9,6,8,0,7,4,0,0,2,3] [12] [] t167489 = true := by
  decide +kernel
def t167488 : CertTree := (.conflictDup 4 6 8 11)
theorem t167488_ok : checkTreeNode 12 85 13 [1,8,6,0,10,7,4,0,12,2,3] [] [] t167488 = true := by
  decide +kernel
def t167487 : CertTree := (.branch false t191779 [(3,t191780),(8,t191781)])
theorem t167487_ok : checkTreeNode 12 85 13 [1,8,6,0,10,7,4,12,0,2,3] [] [] t167487 = true := by
  dsimp only [t167487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191779_ok,t191780_ok,t191781_ok]
  decide +kernel
def t167486 : CertTree := (.branch false t191776 [(7,t191777),(8,t191778)])
theorem t167486_ok : checkTreeNode 12 85 13 [1,8,6,12,10,7,4,0,0,2,3] [] [] t167486 = true := by
  dsimp only [t167486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191776_ok,t191777_ok,t191778_ok]
  decide +kernel
def t167485 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t167485_ok : checkTreeNode 12 85 13 [1,8,6,0,10,7,4,0,0,2,3] [12] [] t167485 = true := by
  decide +kernel
def t167484 : CertTree := (.conflictDup 1 3 8 10)
theorem t167484_ok : checkTreeNode 12 85 13 [1,8,6,10,0,7,4,0,12,2,3] [] [] t167484 = true := by
  decide +kernel
def t167483 : CertTree := (.conflictDup 2 4 6 8)
theorem t167483_ok : checkTreeNode 12 85 13 [1,8,6,10,0,7,4,12,0,2,3] [] [] t167483 = true := by
  decide +kernel
def t167482 : CertTree := (.branch false t191773 [(7,t191774),(8,t191775)])
theorem t167482_ok : checkTreeNode 12 85 13 [1,8,6,10,12,7,4,0,0,2,3] [] [] t167482 = true := by
  dsimp only [t167482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191773_ok,t191774_ok,t191775_ok]
  decide +kernel
def t167481 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167481_ok : checkTreeNode 12 85 13 [1,8,6,10,0,7,4,0,0,2,3] [12] [] t167481 = true := by
  decide +kernel
def t167480 : CertTree := (.advance 8 11 t191772)
theorem t167480_ok : checkTreeNode 12 85 13 [1,11,6,9,7,0,4,0,8,2,3] [] [] t167480 = true := by
  dsimp only [t167480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191772_ok]
  decide +kernel
def t167479 : CertTree := (.branch false t191769 [(5,t191770),(8,t191771)])
theorem t167479_ok : checkTreeNode 12 85 13 [1,9,6,11,7,0,4,8,0,2,3] [] [] t167479 = true := by
  dsimp only [t167479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191769_ok,t191770_ok,t191771_ok]
  decide +kernel
def t167478 : CertTree := (.advance 6 8 t191768)
theorem t167478_ok : checkTreeNode 12 85 13 [1,10,6,0,7,8,4,9,0,2,3] [] [] t167478 = true := by
  dsimp only [t167478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191768_ok]
  decide +kernel
def t131881 : CertTree := (.conflictDup 4 6 7 9)
theorem t131881_ok : checkTreeNode 12 85 12 [1,0,6,0,8,10,4,11,7,2,3] [] [] t131881 = true := by
  decide +kernel
def t131880 : CertTree := (.advance 8 11 t167522)
theorem t131880_ok : checkTreeNode 12 85 12 [1,0,6,11,8,10,4,0,7,2,3] [] [] t131880 = true := by
  dsimp only [t131880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167522_ok]
  decide +kernel
def t131879 : CertTree := (.conflictDup 0 2 8 11)
theorem t131879_ok : checkTreeNode 12 85 12 [1,11,6,0,8,10,4,0,7,2,3] [] [] t131879 = true := by
  decide +kernel
def t131878 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t131878_ok : checkTreeNode 12 85 12 [1,0,6,0,8,10,4,0,7,2,3] [11] [] t131878 = true := by
  decide +kernel
def t131877 : CertTree := (.conflictDup 3 5 7 9)
theorem t131877_ok : checkTreeNode 12 85 12 [1,0,6,10,8,0,4,11,7,2,3] [] [] t131877 = true := by
  decide +kernel
def t131876 : CertTree := (.advance 8 11 t167521)
theorem t131876_ok : checkTreeNode 12 85 12 [1,0,6,10,8,11,4,0,7,2,3] [] [] t131876 = true := by
  dsimp only [t131876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167521_ok]
  decide +kernel
def t131875 : CertTree := (.conflictDup 0 2 8 11)
theorem t131875_ok : checkTreeNode 12 85 12 [1,11,6,10,8,0,4,0,7,2,3] [] [] t131875 = true := by
  decide +kernel
def t131874 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t131874_ok : checkTreeNode 12 85 12 [1,0,6,10,8,0,4,0,7,2,3] [11] [] t131874 = true := by
  decide +kernel
def t131873 : CertTree := (.advance 8 11 t167520)
theorem t131873_ok : checkTreeNode 12 85 12 [1,10,6,0,8,0,4,0,7,2,3] [] [] t131873 = true := by
  dsimp only [t131873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167520_ok]
  decide +kernel
def t131872 : CertTree := (.conflictDup 3 5 7 9)
theorem t131872_ok : checkTreeNode 12 85 12 [1,0,6,8,10,0,4,11,7,2,3] [] [] t131872 = true := by
  decide +kernel
def t131871 : CertTree := (.advance 8 11 t167519)
theorem t131871_ok : checkTreeNode 12 85 12 [1,0,6,8,10,11,4,0,7,2,3] [] [] t131871 = true := by
  dsimp only [t131871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167519_ok]
  decide +kernel
def t131870 : CertTree := (.conflictDup 0 2 8 11)
theorem t131870_ok : checkTreeNode 12 85 12 [1,11,6,8,10,0,4,0,7,2,3] [] [] t131870 = true := by
  decide +kernel
def t131869 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t131869_ok : checkTreeNode 12 85 12 [1,0,6,8,10,0,4,0,7,2,3] [11] [] t131869 = true := by
  decide +kernel
def t131868 : CertTree := (.advance 5 7 t167518)
theorem t131868_ok : checkTreeNode 12 85 12 [1,9,6,0,0,8,4,7,0,2,3] [] [] t131868 = true := by
  dsimp only [t131868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167518_ok]
  decide +kernel
def t131867 : CertTree := (.branch false t167514 [(3,t167515),(5,t167516),(8,t167517)])
theorem t131867_ok : checkTreeNode 12 85 12 [1,9,6,0,8,0,4,7,0,2,3] [] [] t131867 = true := by
  dsimp only [t131867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167514_ok,t167515_ok,t167516_ok,t167517_ok]
  decide +kernel
def t131866 : CertTree := (.branch false t167510 [(4,t167511),(5,t167512),(8,t167513)])
theorem t131866_ok : checkTreeNode 12 85 12 [1,9,6,8,0,0,4,7,0,2,3] [] [] t131866 = true := by
  dsimp only [t131866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167510_ok,t167511_ok,t167512_ok,t167513_ok]
  decide +kernel
def t131865 : CertTree := (.branch false t167506 [(3,t167507),(5,t167508),(8,t167509)])
theorem t131865_ok : checkTreeNode 12 85 12 [1,8,6,0,10,0,4,7,0,2,3] [] [] t131865 = true := by
  dsimp only [t131865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167506_ok,t167507_ok,t167508_ok,t167509_ok]
  decide +kernel
def t131864 : CertTree := (.branch false t167502 [(4,t167503),(5,t167504),(8,t167505)])
theorem t131864_ok : checkTreeNode 12 85 12 [1,8,6,10,0,0,4,7,0,2,3] [] [] t131864 = true := by
  dsimp only [t131864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167502_ok,t167503_ok,t167504_ok,t167505_ok]
  decide +kernel
def t131863 : CertTree := (.branch false t167498 [(1,t167499),(3,t167500),(7,t167501)])
theorem t131863_ok : checkTreeNode 12 85 12 [1,0,6,0,9,7,4,0,8,2,3] [] [] t131863 = true := by
  dsimp only [t131863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167498_ok,t167499_ok,t167500_ok,t167501_ok]
  decide +kernel
def t131862 : CertTree := (.branch false t167494 [(1,t167495),(4,t167496),(7,t167497)])
theorem t131862_ok : checkTreeNode 12 85 12 [1,0,6,9,0,7,4,0,8,2,3] [] [] t131862 = true := by
  dsimp only [t131862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167494_ok,t167495_ok,t167496_ok,t167497_ok]
  decide +kernel
def t131861 : CertTree := (.advance 6 8 t167493)
theorem t131861_ok : checkTreeNode 12 85 12 [1,9,6,0,0,7,4,8,0,2,3] [] [] t131861 = true := by
  dsimp only [t131861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167493_ok]
  decide +kernel
def t131860 : CertTree := (.branch false t167489 [(4,t167490),(7,t167491),(8,t167492)])
theorem t131860_ok : checkTreeNode 12 85 12 [1,9,6,8,0,7,4,0,0,2,3] [] [] t131860 = true := by
  dsimp only [t131860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167489_ok,t167490_ok,t167491_ok,t167492_ok]
  decide +kernel
def t131859 : CertTree := (.branch false t167485 [(3,t167486),(7,t167487),(8,t167488)])
theorem t131859_ok : checkTreeNode 12 85 12 [1,8,6,0,10,7,4,0,0,2,3] [] [] t131859 = true := by
  dsimp only [t131859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167485_ok,t167486_ok,t167487_ok,t167488_ok]
  decide +kernel
def t131858 : CertTree := (.branch false t167481 [(4,t167482),(7,t167483),(8,t167484)])
theorem t131858_ok : checkTreeNode 12 85 12 [1,8,6,10,0,7,4,0,0,2,3] [] [] t131858 = true := by
  dsimp only [t131858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167481_ok,t167482_ok,t167483_ok,t167484_ok]
  decide +kernel
def t131857 : CertTree := (.conflictDup 2 4 6 8)
theorem t131857_ok : checkTreeNode 12 85 12 [1,0,6,9,7,0,4,11,8,2,3] [] [] t131857 = true := by
  decide +kernel
def t131856 : CertTree := (.conflictDup 2 4 5 7)
theorem t131856_ok : checkTreeNode 12 85 12 [1,0,6,9,7,11,4,0,8,2,3] [] [] t131856 = true := by
  decide +kernel
def t131855 : CertTree := (.advance 0 2 t167480)
theorem t131855_ok : checkTreeNode 12 85 12 [1,11,6,9,7,0,4,0,8,2,3] [] [] t131855 = true := by
  dsimp only [t131855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167480_ok]
  decide +kernel
def t131854 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t131854_ok : checkTreeNode 12 85 12 [1,0,6,9,7,0,4,0,8,2,3] [11] [] t131854 = true := by
  decide +kernel
def t131853 : CertTree := (.conflictDup 0 3 8 11)
theorem t131853_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,4,8,11,2,3] [] [] t131853 = true := by
  decide +kernel
def t131852 : CertTree := (.conflictDup 1 3 5 7)
theorem t131852_ok : checkTreeNode 12 85 12 [1,9,6,0,7,11,4,8,0,2,3] [] [] t131852 = true := by
  decide +kernel
def t131851 : CertTree := (.advance 6 8 t167479)
theorem t131851_ok : checkTreeNode 12 85 12 [1,9,6,11,7,0,4,8,0,2,3] [] [] t131851 = true := by
  dsimp only [t131851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167479_ok]
  decide +kernel
def t131850 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131850_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,4,8,0,2,3] [11] [] t131850 = true := by
  decide +kernel
def t131849 : CertTree := (.advance 5 7 t167478)
theorem t131849_ok : checkTreeNode 12 85 12 [1,10,6,0,7,8,4,9,0,2,3] [] [] t131849 = true := by
  dsimp only [t131849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167478_ok]
  decide +kernel
def t131848 : CertTree := (.conflictDup 2 4 8 11)
theorem t131848_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,4,0,11,2,3] [] [] t131848 = true := by
  decide +kernel
def t131847 : CertTree := (.conflictDup 0 3 6 8)
theorem t131847_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,4,11,0,2,3] [] [] t131847 = true := by
  decide +kernel
def t131846 : CertTree := (.conflictDup 0 3 5 7)
theorem t131846_ok : checkTreeNode 12 85 12 [1,8,6,10,7,11,4,0,0,2,3] [] [] t131846 = true := by
  decide +kernel
def t131845 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131845_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,4,0,0,2,3] [11] [] t131845 = true := by
  decide +kernel
def t93679 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t93679_ok : checkTreeNode 12 85 11 [1,0,6,0,8,0,4,10,7,2,3] [] [] t93679 = true := by
  decide +kernel
def t93678 : CertTree := (.branch false t131878 [(1,t131879),(3,t131880),(7,t131881)])
theorem t93678_ok : checkTreeNode 12 85 11 [1,0,6,0,8,10,4,0,7,2,3] [] [] t93678 = true := by
  dsimp only [t93678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131878_ok,t131879_ok,t131880_ok,t131881_ok]
  decide +kernel
def t93677 : CertTree := (.branch false t131874 [(1,t131875),(5,t131876),(7,t131877)])
theorem t93677_ok : checkTreeNode 12 85 11 [1,0,6,10,8,0,4,0,7,2,3] [] [] t93677 = true := by
  dsimp only [t93677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131874_ok,t131875_ok,t131876_ok,t131877_ok]
  decide +kernel
def t93676 : CertTree := (.advance 0 2 t131873)
theorem t93676_ok : checkTreeNode 12 85 11 [1,10,6,0,8,0,4,0,7,2,3] [] [] t93676 = true := by
  dsimp only [t93676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131873_ok]
  decide +kernel
def t93675 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t93675_ok : checkTreeNode 12 85 11 [1,0,6,0,8,0,4,0,7,2,3] [10] [] t93675 = true := by
  decide +kernel
def t93674 : CertTree := (.conflictDup 2 4 6 8)
theorem t93674_ok : checkTreeNode 12 85 11 [1,0,6,8,0,0,4,10,7,2,3] [] [] t93674 = true := by
  decide +kernel
def t93673 : CertTree := (.conflictDup 2 4 5 7)
theorem t93673_ok : checkTreeNode 12 85 11 [1,0,6,8,0,10,4,0,7,2,3] [] [] t93673 = true := by
  decide +kernel
def t93672 : CertTree := (.branch false t131869 [(1,t131870),(5,t131871),(7,t131872)])
theorem t93672_ok : checkTreeNode 12 85 11 [1,0,6,8,10,0,4,0,7,2,3] [] [] t93672 = true := by
  dsimp only [t93672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131869_ok,t131870_ok,t131871_ok,t131872_ok]
  decide +kernel
def t93671 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t93671_ok : checkTreeNode 12 85 11 [1,10,6,8,0,0,4,0,7,2,3] [] [] t93671 = true := by
  decide +kernel
def t93670 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t93670_ok : checkTreeNode 12 85 11 [1,0,6,8,0,0,4,0,7,2,3] [10] [] t93670 = true := by
  decide +kernel
def t93669 : CertTree := (.conflictDup 5 7 8 10)
theorem t93669_ok : checkTreeNode 12 85 11 [1,0,6,0,9,8,4,7,10,2,3] [] [] t93669 = true := by
  decide +kernel
def t93668 : CertTree := (.conflictDup 3 5 5 8)
theorem t93668_ok : checkTreeNode 12 85 11 [1,0,6,10,9,8,4,7,0,2,3] [] [] t93668 = true := by
  decide +kernel
def t93667 : CertTree := (.conflictDup 0 2 6 8)
theorem t93667_ok : checkTreeNode 12 85 11 [1,10,6,0,9,8,4,7,0,2,3] [] [] t93667 = true := by
  decide +kernel
def t93666 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93666_ok : checkTreeNode 12 85 11 [1,0,6,0,9,8,4,7,0,2,3] [10] [] t93666 = true := by
  decide +kernel
def t93665 : CertTree := (.conflictDup 2 4 8 11)
theorem t93665_ok : checkTreeNode 12 85 11 [1,0,6,9,0,8,4,7,10,2,3] [] [] t93665 = true := by
  decide +kernel
def t93664 : CertTree := (.conflictDup 3 5 5 8)
theorem t93664_ok : checkTreeNode 12 85 11 [1,0,6,9,10,8,4,7,0,2,3] [] [] t93664 = true := by
  decide +kernel
def t93663 : CertTree := (.conflictDup 0 2 6 8)
theorem t93663_ok : checkTreeNode 12 85 11 [1,10,6,9,0,8,4,7,0,2,3] [] [] t93663 = true := by
  decide +kernel
def t93662 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93662_ok : checkTreeNode 12 85 11 [1,0,6,9,0,8,4,7,0,2,3] [10] [] t93662 = true := by
  decide +kernel
def t93661 : CertTree := (.advance 6 8 t131868)
theorem t93661_ok : checkTreeNode 12 85 11 [1,9,6,0,0,8,4,7,0,2,3] [] [] t93661 = true := by
  dsimp only [t93661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131868_ok]
  decide +kernel
def t93660 : CertTree := (.conflictDup 4 6 7 9)
theorem t93660_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,4,7,10,2,3] [] [] t93660 = true := by
  decide +kernel
def t93659 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t93659_ok : checkTreeNode 12 85 11 [1,0,6,10,8,9,4,7,0,2,3] [] [] t93659 = true := by
  decide +kernel
def t93658 : CertTree := (.conflictDup 0 2 6 8)
theorem t93658_ok : checkTreeNode 12 85 11 [1,10,6,0,8,9,4,7,0,2,3] [] [] t93658 = true := by
  decide +kernel
def t93657 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93657_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,4,7,0,2,3] [10] [] t93657 = true := by
  decide +kernel
def t93656 : CertTree := (.advance 6 8 t131867)
theorem t93656_ok : checkTreeNode 12 85 11 [1,9,6,0,8,0,4,7,0,2,3] [] [] t93656 = true := by
  dsimp only [t93656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131867_ok]
  decide +kernel
def t93655 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93655_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,4,7,10,2,3] [] [] t93655 = true := by
  decide +kernel
def t93654 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t93654_ok : checkTreeNode 12 85 11 [1,0,6,8,10,9,4,7,0,2,3] [] [] t93654 = true := by
  decide +kernel
def t93653 : CertTree := (.conflictDup 0 2 6 8)
theorem t93653_ok : checkTreeNode 12 85 11 [1,10,6,8,0,9,4,7,0,2,3] [] [] t93653 = true := by
  decide +kernel
def t93652 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93652_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,4,7,0,2,3] [10] [] t93652 = true := by
  decide +kernel
def t93651 : CertTree := (.advance 6 8 t131866)
theorem t93651_ok : checkTreeNode 12 85 11 [1,9,6,8,0,0,4,7,0,2,3] [] [] t93651 = true := by
  dsimp only [t93651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131866_ok]
  decide +kernel
def t93650 : CertTree := (.conflictDup 0 3 8 11)
theorem t93650_ok : checkTreeNode 12 85 11 [1,8,6,0,0,0,4,7,10,2,3] [] [] t93650 = true := by
  decide +kernel
def t93649 : CertTree := (.conflictDup 1 3 5 7)
theorem t93649_ok : checkTreeNode 12 85 11 [1,8,6,0,0,10,4,7,0,2,3] [] [] t93649 = true := by
  decide +kernel
def t93648 : CertTree := (.advance 6 8 t131865)
theorem t93648_ok : checkTreeNode 12 85 11 [1,8,6,0,10,0,4,7,0,2,3] [] [] t93648 = true := by
  dsimp only [t93648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131865_ok]
  decide +kernel
def t93647 : CertTree := (.advance 6 8 t131864)
theorem t93647_ok : checkTreeNode 12 85 11 [1,8,6,10,0,0,4,7,0,2,3] [] [] t93647 = true := by
  dsimp only [t93647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131864_ok]
  decide +kernel
def t93646 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t93646_ok : checkTreeNode 12 85 11 [1,8,6,0,0,0,4,7,0,2,3] [10] [] t93646 = true := by
  decide +kernel
def t93645 : CertTree := (.advance 5 7 t131863)
theorem t93645_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,4,0,8,2,3] [] [] t93645 = true := by
  dsimp only [t93645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131863_ok]
  decide +kernel
def t93644 : CertTree := (.advance 5 7 t131862)
theorem t93644_ok : checkTreeNode 12 85 11 [1,0,6,9,0,7,4,0,8,2,3] [] [] t93644 = true := by
  dsimp only [t93644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131862_ok]
  decide +kernel
def t93643 : CertTree := (.conflictDup 6 8 8 10)
theorem t93643_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,4,8,10,2,3] [] [] t93643 = true := by
  decide +kernel
def t93642 : CertTree := (.conflictDup 3 5 5 8)
theorem t93642_ok : checkTreeNode 12 85 11 [1,0,6,10,9,7,4,8,0,2,3] [] [] t93642 = true := by
  decide +kernel
def t93641 : CertTree := (.conflictDup 0 2 5 7)
theorem t93641_ok : checkTreeNode 12 85 11 [1,10,6,0,9,7,4,8,0,2,3] [] [] t93641 = true := by
  decide +kernel
def t93640 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93640_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,4,8,0,2,3] [10] [] t93640 = true := by
  decide +kernel
def t93639 : CertTree := (.conflictDup 2 4 8 11)
theorem t93639_ok : checkTreeNode 12 85 11 [1,0,6,9,0,7,4,8,10,2,3] [] [] t93639 = true := by
  decide +kernel
def t93638 : CertTree := (.conflictDup 3 5 5 8)
theorem t93638_ok : checkTreeNode 12 85 11 [1,0,6,9,10,7,4,8,0,2,3] [] [] t93638 = true := by
  decide +kernel
def t93637 : CertTree := (.conflictDup 0 2 5 7)
theorem t93637_ok : checkTreeNode 12 85 11 [1,10,6,9,0,7,4,8,0,2,3] [] [] t93637 = true := by
  decide +kernel
def t93636 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93636_ok : checkTreeNode 12 85 11 [1,0,6,9,0,7,4,8,0,2,3] [10] [] t93636 = true := by
  decide +kernel
def t93635 : CertTree := (.advance 5 7 t131861)
theorem t93635_ok : checkTreeNode 12 85 11 [1,9,6,0,0,7,4,8,0,2,3] [] [] t93635 = true := by
  dsimp only [t93635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131861_ok]
  decide +kernel
def t93634 : CertTree := (.conflictDup 4 6 8 11)
theorem t93634_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,4,9,10,2,3] [] [] t93634 = true := by
  decide +kernel
def t93633 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93633_ok : checkTreeNode 12 85 11 [1,0,6,10,8,7,4,9,0,2,3] [] [] t93633 = true := by
  decide +kernel
def t93632 : CertTree := (.conflictDup 0 2 5 7)
theorem t93632_ok : checkTreeNode 12 85 11 [1,10,6,0,8,7,4,9,0,2,3] [] [] t93632 = true := by
  decide +kernel
def t93631 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93631_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,4,9,0,2,3] [10] [] t93631 = true := by
  decide +kernel
def t93630 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93630_ok : checkTreeNode 12 85 11 [1,0,6,8,0,7,4,9,10,2,3] [] [] t93630 = true := by
  decide +kernel
def t93629 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93629_ok : checkTreeNode 12 85 11 [1,0,6,8,10,7,4,9,0,2,3] [] [] t93629 = true := by
  decide +kernel
def t93628 : CertTree := (.conflictDup 0 2 5 7)
theorem t93628_ok : checkTreeNode 12 85 11 [1,10,6,8,0,7,4,9,0,2,3] [] [] t93628 = true := by
  decide +kernel
def t93627 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93627_ok : checkTreeNode 12 85 11 [1,0,6,8,0,7,4,9,0,2,3] [10] [] t93627 = true := by
  decide +kernel
def t93626 : CertTree := (.advance 5 7 t131860)
theorem t93626_ok : checkTreeNode 12 85 11 [1,9,6,8,0,7,4,0,0,2,3] [] [] t93626 = true := by
  dsimp only [t93626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131860_ok]
  decide +kernel
def t93625 : CertTree := (.conflictDup 0 3 8 11)
theorem t93625_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,4,0,10,2,3] [] [] t93625 = true := by
  decide +kernel
def t93624 : CertTree := (.conflictDup 1 3 6 8)
theorem t93624_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,4,10,0,2,3] [] [] t93624 = true := by
  decide +kernel
def t93623 : CertTree := (.advance 5 7 t131859)
theorem t93623_ok : checkTreeNode 12 85 11 [1,8,6,0,10,7,4,0,0,2,3] [] [] t93623 = true := by
  dsimp only [t93623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131859_ok]
  decide +kernel
def t93622 : CertTree := (.advance 5 7 t131858)
theorem t93622_ok : checkTreeNode 12 85 11 [1,8,6,10,0,7,4,0,0,2,3] [] [] t93622 = true := by
  dsimp only [t93622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131858_ok]
  decide +kernel
def t93621 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t93621_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,4,0,0,2,3] [10] [] t93621 = true := by
  decide +kernel
def t93620 : CertTree := (.branch false t131854 [(1,t131855),(5,t131856),(7,t131857)])
theorem t93620_ok : checkTreeNode 12 85 11 [1,0,6,9,7,0,4,0,8,2,3] [] [] t93620 = true := by
  dsimp only [t93620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131854_ok,t131855_ok,t131856_ok,t131857_ok]
  decide +kernel
def t93619 : CertTree := (.conflictDup 6 8 8 10)
theorem t93619_ok : checkTreeNode 12 85 11 [1,0,6,0,7,9,4,8,10,2,3] [] [] t93619 = true := by
  decide +kernel
def t93618 : CertTree := (.conflictDup 2 4 4 6)
theorem t93618_ok : checkTreeNode 12 85 11 [1,0,6,10,7,9,4,8,0,2,3] [] [] t93618 = true := by
  decide +kernel
def t93617 : CertTree := (.conflictDup 1 3 4 6)
theorem t93617_ok : checkTreeNode 12 85 11 [1,10,6,0,7,9,4,8,0,2,3] [] [] t93617 = true := by
  decide +kernel
def t93616 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93616_ok : checkTreeNode 12 85 11 [1,0,6,0,7,9,4,8,0,2,3] [10] [] t93616 = true := by
  decide +kernel
def t93615 : CertTree := (.branch false t131850 [(3,t131851),(5,t131852),(8,t131853)])
theorem t93615_ok : checkTreeNode 12 85 11 [1,9,6,0,7,0,4,8,0,2,3] [] [] t93615 = true := by
  dsimp only [t93615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131850_ok,t131851_ok,t131852_ok,t131853_ok]
  decide +kernel
def t93614 : CertTree := (.conflictDup 6 8 8 11)
theorem t93614_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,4,10,9,2,3] [] [] t93614 = true := by
  decide +kernel
def t93613 : CertTree := (.dual 10002 [(625,p 0x5cb41c5a0c2105162882),(938,p 0x1121070e1882),(625,p 0xa1082)] [])
theorem t93613_ok : checkTreeNode 12 85 11 [1,0,6,10,7,8,4,0,9,2,3] [] [] t93613 = true := by
  decide +kernel
def t93612 : CertTree := (.conflictDup 0 2 8 10)
theorem t93612_ok : checkTreeNode 12 85 11 [1,10,6,0,7,8,4,0,9,2,3] [] [] t93612 = true := by
  decide +kernel
def t93611 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t93611_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,4,0,9,2,3] [10] [] t93611 = true := by
  decide +kernel
def t93610 : CertTree := (.conflictDup 4 6 8 11)
theorem t93610_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,4,9,10,2,3] [] [] t93610 = true := by
  decide +kernel
def t93609 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93609_ok : checkTreeNode 12 85 11 [1,0,6,10,7,8,4,9,0,2,3] [] [] t93609 = true := by
  decide +kernel
def t93608 : CertTree := (.advance 0 2 t131849)
theorem t93608_ok : checkTreeNode 12 85 11 [1,10,6,0,7,8,4,9,0,2,3] [] [] t93608 = true := by
  dsimp only [t93608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131849_ok]
  decide +kernel
def t93607 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93607_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,4,9,0,2,3] [10] [] t93607 = true := by
  decide +kernel
def t93606 : CertTree := (.conflictDup 0 3 8 11)
theorem t93606_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,4,0,10,2,3] [] [] t93606 = true := by
  decide +kernel
def t93605 : CertTree := (.conflictDup 1 3 6 8)
theorem t93605_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,4,10,0,2,3] [] [] t93605 = true := by
  decide +kernel
def t93604 : CertTree := (.conflictDup 1 3 5 7)
theorem t93604_ok : checkTreeNode 12 85 11 [1,8,6,0,7,10,4,0,0,2,3] [] [] t93604 = true := by
  decide +kernel
def t93603 : CertTree := (.branch false t131845 [(5,t131846),(7,t131847),(8,t131848)])
theorem t93603_ok : checkTreeNode 12 85 11 [1,8,6,10,7,0,4,0,0,2,3] [] [] t93603 = true := by
  dsimp only [t93603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131845_ok,t131846_ok,t131847_ok,t131848_ok]
  decide +kernel
def t93602 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t93602_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,4,0,0,2,3] [10] [] t93602 = true := by
  decide +kernel
def t56929 : CertTree := (.branch false t93675 [(1,t93676),(3,t93677),(5,t93678),(7,t93679)])
theorem t56929_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,4,0,7,2,3] [] [] t56929 = true := by
  dsimp only [t56929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93675_ok,t93676_ok,t93677_ok,t93678_ok,t93679_ok]
  decide +kernel
def t56928 : CertTree := (.branch false t93670 [(1,t93671),(4,t93672),(5,t93673),(7,t93674)])
theorem t56928_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,4,0,7,2,3] [] [] t56928 = true := by
  dsimp only [t56928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93670_ok,t93671_ok,t93672_ok,t93673_ok,t93674_ok]
  decide +kernel
def t56927 : CertTree := (.conflictDup 6 8 8 10)
theorem t56927_ok : checkTreeNode 12 85 10 [1,0,6,0,0,8,4,7,9,2,3] [] [] t56927 = true := by
  decide +kernel
def t56926 : CertTree := (.branch false t93666 [(1,t93667),(3,t93668),(8,t93669)])
theorem t56926_ok : checkTreeNode 12 85 10 [1,0,6,0,9,8,4,7,0,2,3] [] [] t56926 = true := by
  dsimp only [t56926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93666_ok,t93667_ok,t93668_ok,t93669_ok]
  decide +kernel
def t56925 : CertTree := (.branch false t93662 [(1,t93663),(4,t93664),(8,t93665)])
theorem t56925_ok : checkTreeNode 12 85 10 [1,0,6,9,0,8,4,7,0,2,3] [] [] t56925 = true := by
  dsimp only [t56925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93662_ok,t93663_ok,t93664_ok,t93665_ok]
  decide +kernel
def t56924 : CertTree := (.advance 0 2 t93661)
theorem t56924_ok : checkTreeNode 12 85 10 [1,9,6,0,0,8,4,7,0,2,3] [] [] t56924 = true := by
  dsimp only [t56924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93661_ok]
  decide +kernel
def t56923 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t56923_ok : checkTreeNode 12 85 10 [1,0,6,0,0,8,4,7,0,2,3] [9] [] t56923 = true := by
  decide +kernel
def t56922 : CertTree := (.conflictDup 6 8 8 10)
theorem t56922_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,4,7,9,2,3] [] [] t56922 = true := by
  decide +kernel
def t56921 : CertTree := (.branch false t93657 [(1,t93658),(3,t93659),(8,t93660)])
theorem t56921_ok : checkTreeNode 12 85 10 [1,0,6,0,8,9,4,7,0,2,3] [] [] t56921 = true := by
  dsimp only [t56921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93657_ok,t93658_ok,t93659_ok,t93660_ok]
  decide +kernel
def t56920 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t56920_ok : checkTreeNode 12 85 10 [1,0,6,9,8,0,4,7,0,2,3] [] [] t56920 = true := by
  decide +kernel
def t56919 : CertTree := (.advance 0 2 t93656)
theorem t56919_ok : checkTreeNode 12 85 10 [1,9,6,0,8,0,4,7,0,2,3] [] [] t56919 = true := by
  dsimp only [t56919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93656_ok]
  decide +kernel
def t56918 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56918_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,4,7,0,2,3] [9] [] t56918 = true := by
  decide +kernel
def t56917 : CertTree := (.conflictDup 2 4 8 11)
theorem t56917_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,4,7,9,2,3] [] [] t56917 = true := by
  decide +kernel
def t56916 : CertTree := (.branch false t93652 [(1,t93653),(4,t93654),(8,t93655)])
theorem t56916_ok : checkTreeNode 12 85 10 [1,0,6,8,0,9,4,7,0,2,3] [] [] t56916 = true := by
  dsimp only [t56916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93652_ok,t93653_ok,t93654_ok,t93655_ok]
  decide +kernel
def t56915 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t56915_ok : checkTreeNode 12 85 10 [1,0,6,8,9,0,4,7,0,2,3] [] [] t56915 = true := by
  decide +kernel
def t56914 : CertTree := (.advance 0 2 t93651)
theorem t56914_ok : checkTreeNode 12 85 10 [1,9,6,8,0,0,4,7,0,2,3] [] [] t56914 = true := by
  dsimp only [t56914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93651_ok]
  decide +kernel
def t56913 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56913_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,4,7,0,2,3] [9] [] t56913 = true := by
  decide +kernel
def t56912 : CertTree := (.branch false t93646 [(3,t93647),(4,t93648),(5,t93649),(8,t93650)])
theorem t56912_ok : checkTreeNode 12 85 10 [1,8,6,0,0,0,4,7,0,2,3] [] [] t56912 = true := by
  dsimp only [t56912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93646_ok,t93647_ok,t93648_ok,t93649_ok,t93650_ok]
  decide +kernel
def t56911 : CertTree := (.conflictDup 6 8 8 11)
theorem t56911_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,4,9,8,2,3] [] [] t56911 = true := by
  decide +kernel
def t56910 : CertTree := (.advance 8 10 t93645)
theorem t56910_ok : checkTreeNode 12 85 10 [1,0,6,0,9,7,4,0,8,2,3] [] [] t56910 = true := by
  dsimp only [t56910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93645_ok]
  decide +kernel
def t56909 : CertTree := (.advance 8 10 t93644)
theorem t56909_ok : checkTreeNode 12 85 10 [1,0,6,9,0,7,4,0,8,2,3] [] [] t56909 = true := by
  dsimp only [t56909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93644_ok]
  decide +kernel
def t56908 : CertTree := (.conflictDup 0 2 8 10)
theorem t56908_ok : checkTreeNode 12 85 10 [1,9,6,0,0,7,4,0,8,2,3] [] [] t56908 = true := by
  decide +kernel
def t56907 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t56907_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,4,0,8,2,3] [9] [] t56907 = true := by
  decide +kernel
def t56906 : CertTree := (.conflictDup 5 7 8 10)
theorem t56906_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,4,8,9,2,3] [] [] t56906 = true := by
  decide +kernel
def t56905 : CertTree := (.branch false t93640 [(1,t93641),(3,t93642),(8,t93643)])
theorem t56905_ok : checkTreeNode 12 85 10 [1,0,6,0,9,7,4,8,0,2,3] [] [] t56905 = true := by
  dsimp only [t56905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93640_ok,t93641_ok,t93642_ok,t93643_ok]
  decide +kernel
def t56904 : CertTree := (.branch false t93636 [(1,t93637),(4,t93638),(8,t93639)])
theorem t56904_ok : checkTreeNode 12 85 10 [1,0,6,9,0,7,4,8,0,2,3] [] [] t56904 = true := by
  dsimp only [t56904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93636_ok,t93637_ok,t93638_ok,t93639_ok]
  decide +kernel
def t56903 : CertTree := (.advance 0 2 t93635)
theorem t56903_ok : checkTreeNode 12 85 10 [1,9,6,0,0,7,4,8,0,2,3] [] [] t56903 = true := by
  dsimp only [t56903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93635_ok]
  decide +kernel
def t56902 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t56902_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,4,8,0,2,3] [9] [] t56902 = true := by
  decide +kernel
def t56901 : CertTree := (.conflictDup 5 7 8 10)
theorem t56901_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,4,0,9,2,3] [] [] t56901 = true := by
  decide +kernel
def t56900 : CertTree := (.branch false t93631 [(1,t93632),(3,t93633),(8,t93634)])
theorem t56900_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,4,9,0,2,3] [] [] t56900 = true := by
  dsimp only [t56900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93631_ok,t93632_ok,t93633_ok,t93634_ok]
  decide +kernel
def t56899 : CertTree := (.conflictDup 2 4 4 6)
theorem t56899_ok : checkTreeNode 12 85 10 [1,0,6,9,8,7,4,0,0,2,3] [] [] t56899 = true := by
  decide +kernel
def t56898 : CertTree := (.conflictDup 1 3 4 6)
theorem t56898_ok : checkTreeNode 12 85 10 [1,9,6,0,8,7,4,0,0,2,3] [] [] t56898 = true := by
  decide +kernel
def t56897 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56897_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,4,0,0,2,3] [9] [] t56897 = true := by
  decide +kernel
def t56896 : CertTree := (.conflictDup 2 4 8 11)
theorem t56896_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,4,0,9,2,3] [] [] t56896 = true := by
  decide +kernel
def t56895 : CertTree := (.branch false t93627 [(1,t93628),(4,t93629),(8,t93630)])
theorem t56895_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,4,9,0,2,3] [] [] t56895 = true := by
  dsimp only [t56895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93627_ok,t93628_ok,t93629_ok,t93630_ok]
  decide +kernel
def t56894 : CertTree := (.dual 10000 [(714,p 0x175cb41c4a0c2105162882),(238,p 0xba2420e2106122082),(715,p 0x5d121070e1882)] [])
theorem t56894_ok : checkTreeNode 12 85 10 [1,0,6,8,9,7,4,0,0,2,3] [] [] t56894 = true := by
  decide +kernel
def t56893 : CertTree := (.advance 0 2 t93626)
theorem t56893_ok : checkTreeNode 12 85 10 [1,9,6,8,0,7,4,0,0,2,3] [] [] t56893 = true := by
  dsimp only [t56893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93626_ok]
  decide +kernel
def t56892 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56892_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,4,0,0,2,3] [9] [] t56892 = true := by
  decide +kernel
def t56891 : CertTree := (.branch false t93621 [(3,t93622),(4,t93623),(7,t93624),(8,t93625)])
theorem t56891_ok : checkTreeNode 12 85 10 [1,8,6,0,0,7,4,0,0,2,3] [] [] t56891 = true := by
  dsimp only [t56891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93621_ok,t93622_ok,t93623_ok,t93624_ok,t93625_ok]
  decide +kernel
def t56890 : CertTree := (.conflictDup 6 8 8 11)
theorem t56890_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,4,9,8,2,3] [] [] t56890 = true := by
  decide +kernel
def t56889 : CertTree := (.conflictDup 5 7 8 11)
theorem t56889_ok : checkTreeNode 12 85 10 [1,0,6,0,7,9,4,0,8,2,3] [] [] t56889 = true := by
  decide +kernel
def t56888 : CertTree := (.advance 8 10 t93620)
theorem t56888_ok : checkTreeNode 12 85 10 [1,0,6,9,7,0,4,0,8,2,3] [] [] t56888 = true := by
  dsimp only [t56888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93620_ok]
  decide +kernel
def t56887 : CertTree := (.conflictDup 0 2 8 10)
theorem t56887_ok : checkTreeNode 12 85 10 [1,9,6,0,7,0,4,0,8,2,3] [] [] t56887 = true := by
  decide +kernel
def t56886 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t56886_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,4,0,8,2,3] [9] [] t56886 = true := by
  decide +kernel
def t56885 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56885_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,4,8,9,2,3] [] [] t56885 = true := by
  decide +kernel
def t56884 : CertTree := (.branch false t93616 [(1,t93617),(3,t93618),(8,t93619)])
theorem t56884_ok : checkTreeNode 12 85 10 [1,0,6,0,7,9,4,8,0,2,3] [] [] t56884 = true := by
  dsimp only [t56884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93616_ok,t93617_ok,t93618_ok,t93619_ok]
  decide +kernel
def t56883 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56883_ok : checkTreeNode 12 85 10 [1,0,6,9,7,0,4,8,0,2,3] [] [] t56883 = true := by
  decide +kernel
def t56882 : CertTree := (.advance 0 2 t93615)
theorem t56882_ok : checkTreeNode 12 85 10 [1,9,6,0,7,0,4,8,0,2,3] [] [] t56882 = true := by
  dsimp only [t56882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93615_ok]
  decide +kernel
def t56881 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56881_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,4,8,0,2,3] [9] [] t56881 = true := by
  decide +kernel
def t56880 : CertTree := (.branch false t93611 [(1,t93612),(3,t93613),(7,t93614)])
theorem t56880_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,4,0,9,2,3] [] [] t56880 = true := by
  dsimp only [t56880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93611_ok,t93612_ok,t93613_ok,t93614_ok]
  decide +kernel
def t56879 : CertTree := (.branch false t93607 [(1,t93608),(3,t93609),(8,t93610)])
theorem t56879_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,4,9,0,2,3] [] [] t56879 = true := by
  dsimp only [t56879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93607_ok,t93608_ok,t93609_ok,t93610_ok]
  decide +kernel
def t56878 : CertTree := (.conflictDup 2 4 4 6)
theorem t56878_ok : checkTreeNode 12 85 10 [1,0,6,9,7,8,4,0,0,2,3] [] [] t56878 = true := by
  decide +kernel
def t56877 : CertTree := (.conflictDup 1 3 4 6)
theorem t56877_ok : checkTreeNode 12 85 10 [1,9,6,0,7,8,4,0,0,2,3] [] [] t56877 = true := by
  decide +kernel
def t56876 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56876_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,4,0,0,2,3] [9] [] t56876 = true := by
  decide +kernel
def t56875 : CertTree := (.conflictDup 2 4 8 11)
theorem t56875_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,4,0,9,2,3] [] [] t56875 = true := by
  decide +kernel
def t56874 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56874_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,4,9,0,2,3] [] [] t56874 = true := by
  decide +kernel
def t56873 : CertTree := (.dual 10000 [(106,p 0x5d72d0716830b414420821031e3882),(639,p 0x175cb41c420c2105162882),(851,p 0x5d121070e1882),(106,p 0x25290a1082)] [])
theorem t56873_ok : checkTreeNode 12 85 10 [1,0,6,8,7,9,4,0,0,2,3] [] [] t56873 = true := by
  decide +kernel
def t56872 : CertTree := (.conflictDup 1 3 3 5)
theorem t56872_ok : checkTreeNode 12 85 10 [1,9,6,8,7,0,4,0,0,2,3] [] [] t56872 = true := by
  decide +kernel
def t56871 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t56871_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,4,0,0,2,3] [9] [] t56871 = true := by
  decide +kernel
def t56870 : CertTree := (.branch false t93602 [(3,t93603),(5,t93604),(7,t93605),(8,t93606)])
theorem t56870_ok : checkTreeNode 12 85 10 [1,8,6,0,7,0,4,0,0,2,3] [] [] t56870 = true := by
  dsimp only [t56870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93602_ok,t93603_ok,t93604_ok,t93605_ok,t93606_ok]
  decide +kernel
def t30409 : CertTree := (.conflictDup 6 8 8 11)
theorem t30409_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,8,7,2,3] [] [] t30409 = true := by
  decide +kernel
def t30408 : CertTree := (.conflictDup 5 7 8 11)
theorem t30408_ok : checkTreeNode 12 85 9 [1,0,6,0,0,8,4,0,7,2,3] [] [] t30408 = true := by
  decide +kernel
def t30407 : CertTree := (.advance 8 10 t56929)
theorem t30407_ok : checkTreeNode 12 85 9 [1,0,6,0,8,0,4,0,7,2,3] [] [] t30407 = true := by
  dsimp only [t30407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56929_ok]
  decide +kernel
def t30406 : CertTree := (.advance 8 10 t56928)
theorem t30406_ok : checkTreeNode 12 85 9 [1,0,6,8,0,0,4,0,7,2,3] [] [] t30406 = true := by
  dsimp only [t30406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56928_ok]
  decide +kernel
def t30405 : CertTree := (.conflictDup 0 2 8 10)
theorem t30405_ok : checkTreeNode 12 85 9 [1,8,6,0,0,0,4,0,7,2,3] [] [] t30405 = true := by
  decide +kernel
def t30404 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t30404_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,0,7,2,3] [8] [] t30404 = true := by
  decide +kernel
def t30403 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t30403_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,7,8,2,3] [] [] t30403 = true := by
  decide +kernel
def t30402 : CertTree := (.branch false t56923 [(1,t56924),(3,t56925),(4,t56926),(8,t56927)])
theorem t30402_ok : checkTreeNode 12 85 9 [1,0,6,0,0,8,4,7,0,2,3] [] [] t30402 = true := by
  dsimp only [t30402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56923_ok,t56924_ok,t56925_ok,t56926_ok,t56927_ok]
  decide +kernel
def t30401 : CertTree := (.branch false t56918 [(1,t56919),(3,t56920),(5,t56921),(8,t56922)])
theorem t30401_ok : checkTreeNode 12 85 9 [1,0,6,0,8,0,4,7,0,2,3] [] [] t30401 = true := by
  dsimp only [t30401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56918_ok,t56919_ok,t56920_ok,t56921_ok,t56922_ok]
  decide +kernel
def t30400 : CertTree := (.branch false t56913 [(1,t56914),(4,t56915),(5,t56916),(8,t56917)])
theorem t30400_ok : checkTreeNode 12 85 9 [1,0,6,8,0,0,4,7,0,2,3] [] [] t30400 = true := by
  dsimp only [t30400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56913_ok,t56914_ok,t56915_ok,t56916_ok,t56917_ok]
  decide +kernel
def t30399 : CertTree := (.advance 0 2 t56912)
theorem t30399_ok : checkTreeNode 12 85 9 [1,8,6,0,0,0,4,7,0,2,3] [] [] t30399 = true := by
  dsimp only [t30399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56912_ok]
  decide +kernel
def t30398 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t30398_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,7,0,2,3] [8] [] t30398 = true := by
  decide +kernel
def t30397 : CertTree := (.branch false t56907 [(1,t56908),(3,t56909),(4,t56910),(7,t56911)])
theorem t30397_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,4,0,8,2,3] [] [] t30397 = true := by
  dsimp only [t30397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56907_ok,t56908_ok,t56909_ok,t56910_ok,t56911_ok]
  decide +kernel
def t30396 : CertTree := (.branch false t56902 [(1,t56903),(3,t56904),(4,t56905),(8,t56906)])
theorem t30396_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,4,8,0,2,3] [] [] t30396 = true := by
  dsimp only [t30396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56902_ok,t56903_ok,t56904_ok,t56905_ok,t56906_ok]
  decide +kernel
def t30395 : CertTree := (.branch false t56897 [(1,t56898),(3,t56899),(7,t56900),(8,t56901)])
theorem t30395_ok : checkTreeNode 12 85 9 [1,0,6,0,8,7,4,0,0,2,3] [] [] t30395 = true := by
  dsimp only [t30395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56897_ok,t56898_ok,t56899_ok,t56900_ok,t56901_ok]
  decide +kernel
def t30394 : CertTree := (.branch false t56892 [(1,t56893),(4,t56894),(7,t56895),(8,t56896)])
theorem t30394_ok : checkTreeNode 12 85 9 [1,0,6,8,0,7,4,0,0,2,3] [] [] t30394 = true := by
  dsimp only [t30394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56892_ok,t56893_ok,t56894_ok,t56895_ok,t56896_ok]
  decide +kernel
def t30393 : CertTree := (.advance 0 2 t56891)
theorem t30393_ok : checkTreeNode 12 85 9 [1,8,6,0,0,7,4,0,0,2,3] [] [] t30393 = true := by
  dsimp only [t30393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56891_ok]
  decide +kernel
def t30392 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t30392_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,4,0,0,2,3] [8] [] t30392 = true := by
  decide +kernel
def t30391 : CertTree := (.branch false t56886 [(1,t56887),(3,t56888),(5,t56889),(7,t56890)])
theorem t30391_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,4,0,8,2,3] [] [] t30391 = true := by
  dsimp only [t30391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56886_ok,t56887_ok,t56888_ok,t56889_ok,t56890_ok]
  decide +kernel
def t30390 : CertTree := (.branch false t56881 [(1,t56882),(3,t56883),(5,t56884),(8,t56885)])
theorem t30390_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,4,8,0,2,3] [] [] t30390 = true := by
  dsimp only [t30390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56881_ok,t56882_ok,t56883_ok,t56884_ok,t56885_ok]
  decide +kernel
def t30389 : CertTree := (.branch false t56876 [(1,t56877),(3,t56878),(7,t56879),(8,t56880)])
theorem t30389_ok : checkTreeNode 12 85 9 [1,0,6,0,7,8,4,0,0,2,3] [] [] t30389 = true := by
  dsimp only [t30389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56876_ok,t56877_ok,t56878_ok,t56879_ok,t56880_ok]
  decide +kernel
def t30388 : CertTree := (.branch false t56871 [(1,t56872),(5,t56873),(7,t56874),(8,t56875)])
theorem t30388_ok : checkTreeNode 12 85 9 [1,0,6,8,7,0,4,0,0,2,3] [] [] t30388 = true := by
  dsimp only [t30388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56871_ok,t56872_ok,t56873_ok,t56874_ok,t56875_ok]
  decide +kernel
def t30387 : CertTree := (.advance 0 2 t56870)
theorem t30387_ok : checkTreeNode 12 85 9 [1,8,6,0,7,0,4,0,0,2,3] [] [] t30387 = true := by
  dsimp only [t30387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56870_ok]
  decide +kernel
def t30386 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t30386_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,4,0,0,2,3] [8] [] t30386 = true := by
  decide +kernel
def t15343 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t15343_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,4,0,0,2,3] [7] [] t15343 = true := by
  decide +kernel
def t15342 : CertTree := (.branch false t30404 [(1,t30405),(3,t30406),(4,t30407),(5,t30408),(7,t30409)])
theorem t15342_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,4,0,7,2,3] [] [] t15342 = true := by
  dsimp only [t15342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30404_ok,t30405_ok,t30406_ok,t30407_ok,t30408_ok,t30409_ok]
  decide +kernel
def t15341 : CertTree := (.branch false t30398 [(1,t30399),(3,t30400),(4,t30401),(5,t30402),(8,t30403)])
theorem t15341_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,4,7,0,2,3] [] [] t15341 = true := by
  dsimp only [t15341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30398_ok,t30399_ok,t30400_ok,t30401_ok,t30402_ok,t30403_ok]
  decide +kernel
def t15340 : CertTree := (.branch false t30392 [(1,t30393),(3,t30394),(4,t30395),(7,t30396),(8,t30397)])
theorem t15340_ok : checkTreeNode 12 85 8 [1,0,6,0,0,7,4,0,0,2,3] [] [] t15340 = true := by
  dsimp only [t15340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30392_ok,t30393_ok,t30394_ok,t30395_ok,t30396_ok,t30397_ok]
  decide +kernel
def t15339 : CertTree := (.branch false t30386 [(1,t30387),(3,t30388),(5,t30389),(7,t30390),(8,t30391)])
theorem t15339_ok : checkTreeNode 12 85 8 [1,0,6,0,7,0,4,0,0,2,3] [] [] t15339 = true := by
  dsimp only [t15339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30386_ok,t30387_ok,t30388_ok,t30389_ok,t30390_ok,t30391_ok]
  decide +kernel
end Pure12L85
