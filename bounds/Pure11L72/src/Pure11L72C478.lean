import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230035 : CertTree := (.conflictDup 2 5 7 9)
theorem t230035_ok : checkTreeNode 11 72 18 [1,8,3,15,4,10,6,17,5,2] [13] [] t230035 = true := by
  decide +kernel
def t230034 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230034_ok : checkTreeNode 11 72 18 [1,8,3,15,4,10,6,0,5,2] [17,13] [] t230034 = true := by
  decide +kernel
def t230033 : CertTree := (.conflictDup 0 4 6 10)
theorem t230033_ok : checkTreeNode 11 72 18 [1,17,3,8,4,6,13,9,5,2] [] [] t230033 = true := by
  decide +kernel
def t230032 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t230032_ok : checkTreeNode 11 72 18 [1,0,3,8,4,6,13,9,5,2] [17] [] t230032 = true := by
  decide +kernel
def t229089 : CertTree := (.conflictDup 1 5 6 9)
theorem t229089_ok : checkTreeNode 11 72 17 [1,7,3,16,5,4,13,6,12,2] [15] [] t229089 = true := by
  decide +kernel
def t229088 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229088_ok : checkTreeNode 11 72 17 [1,7,3,0,5,4,13,6,12,2] [16,15] [] t229088 = true := by
  decide +kernel
def t229087 : CertTree := (.conflictDup 2 6 7 10)
theorem t229087_ok : checkTreeNode 11 72 17 [1,11,3,5,13,4,6,16,7,2] [] [] t229087 = true := by
  decide +kernel
def t229086 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229086_ok : checkTreeNode 11 72 17 [1,11,3,5,13,4,6,0,7,2] [16] [] t229086 = true := by
  decide +kernel
def t229085 : CertTree := (.branch false t230034 [(7,t230035)])
theorem t229085_ok : checkTreeNode 11 72 17 [1,8,3,15,4,10,6,0,5,2] [13] [] t229085 = true := by
  dsimp only [t229085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230034_ok,t230035_ok]
  decide +kernel
def t229084 : CertTree := (.branch false t230032 [(1,t230033)])
theorem t229084_ok : checkTreeNode 11 72 17 [1,0,3,8,4,6,13,9,5,2] [] [] t229084 = true := by
  dsimp only [t229084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230032_ok,t230033_ok]
  decide +kernel
def t226897 : CertTree := (.conflictDup 3 5 7 10)
theorem t226897_ok : checkTreeNode 11 72 16 [1,7,3,15,5,4,13,6,12,2] [] [] t226897 = true := by
  decide +kernel
def t226896 : CertTree := (.branch false t229088 [(3,t229089)])
theorem t226896_ok : checkTreeNode 11 72 16 [1,7,3,0,5,4,13,6,12,2] [15] [] t226896 = true := by
  dsimp only [t226896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229088_ok,t229089_ok]
  decide +kernel
def t226895 : CertTree := (.branch false t229086 [(7,t229087)])
theorem t226895_ok : checkTreeNode 11 72 16 [1,11,3,5,13,4,6,0,7,2] [] [] t226895 = true := by
  dsimp only [t226895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229086_ok,t229087_ok]
  decide +kernel
def t226894 : CertTree := (.conflictDup 2 4 7 9)
theorem t226894_ok : checkTreeNode 11 72 16 [1,5,3,15,12,4,10,7,11,2] [] [] t226894 = true := by
  decide +kernel
def t226893 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t226893_ok : checkTreeNode 11 72 16 [1,5,3,0,12,4,10,7,11,2] [15] [] t226893 = true := by
  decide +kernel
def t226892 : CertTree := (.conflictDup 2 4 7 9)
theorem t226892_ok : checkTreeNode 11 72 16 [1,5,3,15,10,4,12,7,11,2] [] [] t226892 = true := by
  decide +kernel
def t226891 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t226891_ok : checkTreeNode 11 72 16 [1,5,3,0,10,4,12,7,11,2] [15] [] t226891 = true := by
  decide +kernel
def t226890 : CertTree := (.conflictDup 4 7 7 9)
theorem t226890_ok : checkTreeNode 11 72 16 [1,8,3,0,4,10,6,15,5,2] [13] [] t226890 = true := by
  decide +kernel
def t226889 : CertTree := (.advance 5 7 t229085)
theorem t226889_ok : checkTreeNode 11 72 16 [1,8,3,15,4,10,6,0,5,2] [13] [] t226889 = true := by
  dsimp only [t226889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229085_ok]
  decide +kernel
def t226888 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t226888_ok : checkTreeNode 11 72 16 [1,8,3,0,4,10,6,0,5,2] [15,13] [] t226888 = true := by
  decide +kernel
def t226887 : CertTree := (.conflictDup 0 4 7 10)
theorem t226887_ok : checkTreeNode 11 72 16 [1,8,3,10,4,0,6,15,5,2] [] [] t226887 = true := by
  decide +kernel
def t226886 : CertTree := (.conflictDup 1 4 5 7)
theorem t226886_ok : checkTreeNode 11 72 16 [1,8,3,10,4,15,6,0,5,2] [] [] t226886 = true := by
  decide +kernel
def t226885 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t226885_ok : checkTreeNode 11 72 16 [1,8,3,10,4,0,6,0,5,2] [15] [] t226885 = true := by
  decide +kernel
def t226884 : CertTree := (.advance 7 10 t229084)
theorem t226884_ok : checkTreeNode 11 72 16 [1,0,3,8,4,6,13,9,5,2] [] [] t226884 = true := by
  dsimp only [t226884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229084_ok]
  decide +kernel
def t226883 : CertTree := (.conflictDup 1 6 6 10)
theorem t226883_ok : checkTreeNode 11 72 16 [1,8,3,14,4,6,13,15,5,2] [] [] t226883 = true := by
  decide +kernel
def t226882 : CertTree := (.dual 1 [] [])
theorem t226882_ok : checkTreeNode 11 72 16 [1,8,3,14,4,6,13,0,5,2] [15] [] t226882 = true := by
  decide +kernel
def t226881 : CertTree := (.conflictDup 5 7 7 10)
theorem t226881_ok : checkTreeNode 11 72 16 [1,8,3,13,4,6,15,14,5,2] [] [] t226881 = true := by
  decide +kernel
def t226880 : CertTree := (.dual 1 [] [])
theorem t226880_ok : checkTreeNode 11 72 16 [1,8,3,13,4,6,0,14,5,2] [15] [] t226880 = true := by
  decide +kernel
def t222700 : CertTree := (.branch false t226896 [(3,t226897)])
theorem t222700_ok : checkTreeNode 11 72 15 [1,7,3,0,5,4,13,6,12,2] [] [] t222700 = true := by
  dsimp only [t222700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226896_ok,t226897_ok]
  decide +kernel
def t222699 : CertTree := (.advance 0 3 t226895)
theorem t222699_ok : checkTreeNode 11 72 15 [1,11,3,5,13,4,6,0,7,2] [] [] t222699 = true := by
  dsimp only [t222699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226895_ok]
  decide +kernel
def t222698 : CertTree := (.conflictDup 0 5 6 10)
theorem t222698_ok : checkTreeNode 11 72 15 [1,5,3,13,11,4,14,7,10,2] [] [] t222698 = true := by
  decide +kernel
def t222697 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t222697_ok : checkTreeNode 11 72 15 [1,5,3,13,11,4,0,7,10,2] [14] [] t222697 = true := by
  decide +kernel
def t222696 : CertTree := (.branch false t226893 [(3,t226894)])
theorem t222696_ok : checkTreeNode 11 72 15 [1,5,3,0,12,4,10,7,11,2] [] [] t222696 = true := by
  dsimp only [t222696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226893_ok,t226894_ok]
  decide +kernel
def t222695 : CertTree := (.branch false t226891 [(3,t226892)])
theorem t222695_ok : checkTreeNode 11 72 15 [1,5,3,0,10,4,12,7,11,2] [] [] t222695 = true := by
  dsimp only [t222695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226891_ok,t226892_ok]
  decide +kernel
def t222694 : CertTree := (.branch false t226888 [(3,t226889),(7,t226890)])
theorem t222694_ok : checkTreeNode 11 72 15 [1,8,3,0,4,10,6,0,5,2] [13] [] t222694 = true := by
  dsimp only [t222694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226888_ok,t226889_ok,t226890_ok]
  decide +kernel
def t222693 : CertTree := (.branch false t226885 [(5,t226886),(7,t226887)])
theorem t222693_ok : checkTreeNode 11 72 15 [1,8,3,10,4,0,6,0,5,2] [] [] t222693 = true := by
  dsimp only [t222693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226885_ok,t226886_ok,t226887_ok]
  decide +kernel
def t222692 : CertTree := (.advance 2 5 t226884)
theorem t222692_ok : checkTreeNode 11 72 15 [1,0,3,8,4,6,13,9,5,2] [] [] t222692 = true := by
  dsimp only [t222692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226884_ok]
  decide +kernel
def t222691 : CertTree := (.conflictDup 5 7 7 10)
theorem t222691_ok : checkTreeNode 11 72 15 [1,8,3,0,4,6,14,13,5,2] [] [] t222691 = true := by
  decide +kernel
def t222690 : CertTree := (.conflictDup 3 5 7 9)
theorem t222690_ok : checkTreeNode 11 72 15 [1,8,3,14,4,6,0,13,5,2] [] [] t222690 = true := by
  decide +kernel
def t222689 : CertTree := (.dual 1 [] [])
theorem t222689_ok : checkTreeNode 11 72 15 [1,8,3,0,4,6,0,13,5,2] [14] [] t222689 = true := by
  decide +kernel
def t222688 : CertTree := (.conflictDup 5 7 7 9)
theorem t222688_ok : checkTreeNode 11 72 15 [1,8,3,0,4,6,13,14,5,2] [] [] t222688 = true := by
  decide +kernel
def t222687 : CertTree := (.branch false t226882 [(7,t226883)])
theorem t222687_ok : checkTreeNode 11 72 15 [1,8,3,14,4,6,13,0,5,2] [] [] t222687 = true := by
  dsimp only [t222687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226882_ok,t226883_ok]
  decide +kernel
def t222686 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t222686_ok : checkTreeNode 11 72 15 [1,8,3,0,4,6,13,0,5,2] [14] [] t222686 = true := by
  decide +kernel
def t222685 : CertTree := (.branch false t226880 [(6,t226881)])
theorem t222685_ok : checkTreeNode 11 72 15 [1,8,3,13,4,6,0,14,5,2] [] [] t222685 = true := by
  dsimp only [t222685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226880_ok,t226881_ok]
  decide +kernel
def t222684 : CertTree := (.conflictDup 2 5 5 7)
theorem t222684_ok : checkTreeNode 11 72 15 [1,8,3,13,4,6,14,0,5,2] [] [] t222684 = true := by
  decide +kernel
def t222683 : CertTree := (.dual 1 [] [])
theorem t222683_ok : checkTreeNode 11 72 15 [1,8,3,13,4,6,0,0,5,2] [14] [] t222683 = true := by
  decide +kernel
def t222682 : CertTree := (.conflictDup 2 6 7 10)
theorem t222682_ok : checkTreeNode 11 72 15 [1,0,3,6,4,8,11,14,5,2] [] [] t222682 = true := by
  decide +kernel
def t222681 : CertTree := (.conflictDup 1 4 4 7)
theorem t222681_ok : checkTreeNode 11 72 15 [1,14,3,6,4,8,11,0,5,2] [] [] t222681 = true := by
  decide +kernel
def t222680 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t222680_ok : checkTreeNode 11 72 15 [1,0,3,6,4,8,11,0,5,2] [14] [] t222680 = true := by
  decide +kernel
def t212918 : CertTree := (.advance 8 10 t222700)
theorem t212918_ok : checkTreeNode 11 72 14 [1,7,3,0,5,4,13,6,12,2] [] [] t212918 = true := by
  dsimp only [t212918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222700_ok]
  decide +kernel
def t212917 : CertTree := (.conflictDup 3 5 7 9)
theorem t212917_ok : checkTreeNode 11 72 14 [1,7,3,13,5,4,0,6,12,2] [] [] t212917 = true := by
  decide +kernel
def t212916 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t212916_ok : checkTreeNode 11 72 14 [1,7,3,0,5,4,0,6,12,2] [13] [] t212916 = true := by
  decide +kernel
def t212915 : CertTree := (.conflictDup 4 7 7 10)
theorem t212915_ok : checkTreeNode 11 72 14 [1,7,3,0,5,4,12,6,13,2] [] [] t212915 = true := by
  decide +kernel
def t212914 : CertTree := (.conflictDup 3 5 6 8)
theorem t212914_ok : checkTreeNode 11 72 14 [1,7,3,13,5,4,12,6,0,2] [] [] t212914 = true := by
  decide +kernel
def t212913 : CertTree := (.dual 10 [(1,p 0x54a4a068c41852082902)] [])
theorem t212913_ok : checkTreeNode 11 72 14 [1,7,3,0,5,4,12,6,0,2] [13] [] t212913 = true := by
  decide +kernel
def t212912 : CertTree := (.conflictDup 0 4 7 9)
theorem t212912_ok : checkTreeNode 11 72 14 [1,11,3,5,0,4,6,13,7,2] [] [] t212912 = true := by
  decide +kernel
def t212911 : CertTree := (.advance 1 3 t222699)
theorem t212911_ok : checkTreeNode 11 72 14 [1,11,3,5,13,4,6,0,7,2] [] [] t212911 = true := by
  dsimp only [t212911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222699_ok]
  decide +kernel
def t212910 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t212910_ok : checkTreeNode 11 72 14 [1,11,3,5,0,4,6,0,7,2] [13] [] t212910 = true := by
  decide +kernel
def t212909 : CertTree := (.conflictDup 4 6 7 9)
theorem t212909_ok : checkTreeNode 11 72 14 [1,5,3,0,13,4,11,7,10,2] [] [] t212909 = true := by
  decide +kernel
def t212908 : CertTree := (.conflictDup 0 4 5 8)
theorem t212908_ok : checkTreeNode 11 72 14 [1,5,3,13,0,4,11,7,10,2] [] [] t212908 = true := by
  decide +kernel
def t212907 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t212907_ok : checkTreeNode 11 72 14 [1,5,3,0,0,4,11,7,10,2] [13] [] t212907 = true := by
  decide +kernel
def t212906 : CertTree := (.conflictDup 5 7 7 9)
theorem t212906_ok : checkTreeNode 11 72 14 [1,5,3,0,11,4,13,7,10,2] [] [] t212906 = true := by
  decide +kernel
def t212905 : CertTree := (.branch false t222697 [(6,t222698)])
theorem t212905_ok : checkTreeNode 11 72 14 [1,5,3,13,11,4,0,7,10,2] [] [] t212905 = true := by
  dsimp only [t212905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222697_ok,t222698_ok]
  decide +kernel
def t212904 : CertTree := (.dual 2 [(1,p 0x1ce7122106)] [])
theorem t212904_ok : checkTreeNode 11 72 14 [1,5,3,0,11,4,0,7,10,2] [13] [] t212904 = true := by
  decide +kernel
def t212903 : CertTree := (.advance 5 7 t222696)
theorem t212903_ok : checkTreeNode 11 72 14 [1,5,3,0,12,4,10,7,11,2] [] [] t212903 = true := by
  dsimp only [t212903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222696_ok]
  decide +kernel
def t212902 : CertTree := (.advance 4 6 t222695)
theorem t212902_ok : checkTreeNode 11 72 14 [1,5,3,0,10,4,12,7,11,2] [] [] t212902 = true := by
  dsimp only [t212902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222695_ok]
  decide +kernel
def t212901 : CertTree := (.conflictDup 4 7 7 9)
theorem t212901_ok : checkTreeNode 11 72 14 [1,5,3,0,7,4,12,10,13,2] [] [] t212901 = true := by
  decide +kernel
def t212900 : CertTree := (.conflictDup 0 4 6 8)
theorem t212900_ok : checkTreeNode 11 72 14 [1,5,3,13,7,4,12,10,0,2] [] [] t212900 = true := by
  decide +kernel
def t212899 : CertTree := (.dual 1 [] [])
theorem t212899_ok : checkTreeNode 11 72 14 [1,5,3,0,7,4,12,10,0,2] [13] [] t212899 = true := by
  decide +kernel
def t212898 : CertTree := (.conflictDup 4 6 7 10)
theorem t212898_ok : checkTreeNode 11 72 14 [1,8,3,0,4,13,6,10,5,2] [] [] t212898 = true := by
  decide +kernel
def t212897 : CertTree := (.conflictDup 3 5 7 10)
theorem t212897_ok : checkTreeNode 11 72 14 [1,8,3,13,4,0,6,10,5,2] [] [] t212897 = true := by
  decide +kernel
def t212896 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t212896_ok : checkTreeNode 11 72 14 [1,8,3,0,4,0,6,10,5,2] [13] [] t212896 = true := by
  decide +kernel
def t212895 : CertTree := (.conflictDup 4 7 7 10)
theorem t212895_ok : checkTreeNode 11 72 14 [1,8,3,0,4,10,6,13,5,2] [] [] t212895 = true := by
  decide +kernel
def t212894 : CertTree := (.conflictDup 2 4 5 7)
theorem t212894_ok : checkTreeNode 11 72 14 [1,8,3,13,4,10,6,0,5,2] [] [] t212894 = true := by
  decide +kernel
def t212893 : CertTree := (.advance 4 6 t222694)
theorem t212893_ok : checkTreeNode 11 72 14 [1,8,3,0,4,10,6,0,5,2] [13] [] t212893 = true := by
  dsimp only [t212893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222694_ok]
  decide +kernel
def t212892 : CertTree := (.advance 3 5 t222693)
theorem t212892_ok : checkTreeNode 11 72 14 [1,8,3,10,4,0,6,0,5,2] [] [] t212892 = true := by
  dsimp only [t212892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222693_ok]
  decide +kernel
def t212891 : CertTree := (.advance 7 9 t222692)
theorem t212891_ok : checkTreeNode 11 72 14 [1,0,3,8,4,6,13,9,5,2] [] [] t212891 = true := by
  dsimp only [t212891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222692_ok]
  decide +kernel
def t212890 : CertTree := (.conflictDup 1 3 7 10)
theorem t212890_ok : checkTreeNode 11 72 14 [1,13,3,8,4,6,0,9,5,2] [] [] t212890 = true := by
  decide +kernel
def t212889 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t212889_ok : checkTreeNode 11 72 14 [1,0,3,8,4,6,0,9,5,2] [13] [] t212889 = true := by
  decide +kernel
def t212888 : CertTree := (.branch false t222689 [(3,t222690),(6,t222691)])
theorem t212888_ok : checkTreeNode 11 72 14 [1,8,3,0,4,6,0,13,5,2] [] [] t212888 = true := by
  dsimp only [t212888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222689_ok,t222690_ok,t222691_ok]
  decide +kernel
def t212887 : CertTree := (.branch false t222686 [(3,t222687),(7,t222688)])
theorem t212887_ok : checkTreeNode 11 72 14 [1,8,3,0,4,6,13,0,5,2] [] [] t212887 = true := by
  dsimp only [t212887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222686_ok,t222687_ok,t222688_ok]
  decide +kernel
def t212886 : CertTree := (.branch false t222683 [(6,t222684),(7,t222685)])
theorem t212886_ok : checkTreeNode 11 72 14 [1,8,3,13,4,6,0,0,5,2] [] [] t212886 = true := by
  dsimp only [t212886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222683_ok,t222684_ok,t222685_ok]
  decide +kernel
def t212885 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t212885_ok : checkTreeNode 11 72 14 [1,8,3,0,4,6,0,0,5,2] [13] [] t212885 = true := by
  decide +kernel
def t212884 : CertTree := (.branch false t222680 [(1,t222681),(7,t222682)])
theorem t212884_ok : checkTreeNode 11 72 14 [1,0,3,6,4,8,11,0,5,2] [] [] t212884 = true := by
  dsimp only [t212884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222680_ok,t222681_ok,t222682_ok]
  decide +kernel
def t193740 : CertTree := (.conflictDup 2 5 7 9)
theorem t193740_ok : checkTreeNode 11 72 13 [1,0,3,10,5,4,7,12,6,2] [] [] t193740 = true := by
  decide +kernel
def t193739 : CertTree := (.conflictDup 0 3 4 7)
theorem t193739_ok : checkTreeNode 11 72 13 [1,12,3,10,5,4,7,0,6,2] [] [] t193739 = true := by
  decide +kernel
def t193738 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193738_ok : checkTreeNode 11 72 13 [1,0,3,10,5,4,7,0,6,2] [12] [] t193738 = true := by
  decide +kernel
def t193737 : CertTree := (.branch false t212916 [(3,t212917),(6,t212918)])
theorem t193737_ok : checkTreeNode 11 72 13 [1,7,3,0,5,4,0,6,12,2] [] [] t193737 = true := by
  dsimp only [t193737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212916_ok,t212917_ok,t212918_ok]
  decide +kernel
def t193736 : CertTree := (.branch false t212913 [(3,t212914),(8,t212915)])
theorem t193736_ok : checkTreeNode 11 72 13 [1,7,3,0,5,4,12,6,0,2] [] [] t193736 = true := by
  dsimp only [t193736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212913_ok,t212914_ok,t212915_ok]
  decide +kernel
def t193735 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(1666,p 0xa4a439ce)] [])
theorem t193735_ok : checkTreeNode 11 72 13 [1,7,3,12,5,4,0,6,0,2] [] [] t193735 = true := by
  decide +kernel
def t193734 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t193734_ok : checkTreeNode 11 72 13 [1,7,3,0,5,4,0,6,0,2] [12] [] t193734 = true := by
  decide +kernel
def t193733 : CertTree := (.conflictDup 2 5 7 10)
theorem t193733_ok : checkTreeNode 11 72 13 [1,0,3,5,12,4,6,11,7,2] [] [] t193733 = true := by
  decide +kernel
def t193732 : CertTree := (.conflictDup 1 4 7 10)
theorem t193732_ok : checkTreeNode 11 72 13 [1,12,3,5,0,4,6,11,7,2] [] [] t193732 = true := by
  decide +kernel
def t193731 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193731_ok : checkTreeNode 11 72 13 [1,0,3,5,0,4,6,11,7,2] [12] [] t193731 = true := by
  decide +kernel
def t193730 : CertTree := (.conflictDup 4 7 7 10)
theorem t193730_ok : checkTreeNode 11 72 13 [1,0,3,5,11,4,6,12,7,2] [] [] t193730 = true := by
  decide +kernel
def t193729 : CertTree := (.conflictDup 0 4 4 7)
theorem t193729_ok : checkTreeNode 11 72 13 [1,12,3,5,11,4,6,0,7,2] [] [] t193729 = true := by
  decide +kernel
def t193728 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193728_ok : checkTreeNode 11 72 13 [1,0,3,5,11,4,6,0,7,2] [12] [] t193728 = true := by
  decide +kernel
def t193727 : CertTree := (.branch false t212910 [(4,t212911),(7,t212912)])
theorem t193727_ok : checkTreeNode 11 72 13 [1,11,3,5,0,4,6,0,7,2] [] [] t193727 = true := by
  dsimp only [t193727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212910_ok,t212911_ok,t212912_ok]
  decide +kernel
def t193726 : CertTree := (.branch false t212907 [(3,t212908),(4,t212909)])
theorem t193726_ok : checkTreeNode 11 72 13 [1,5,3,0,0,4,11,7,10,2] [] [] t193726 = true := by
  dsimp only [t193726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212907_ok,t212908_ok,t212909_ok]
  decide +kernel
def t193725 : CertTree := (.branch false t212904 [(3,t212905),(6,t212906)])
theorem t193725_ok : checkTreeNode 11 72 13 [1,5,3,0,11,4,0,7,10,2] [] [] t193725 = true := by
  dsimp only [t193725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212904_ok,t212905_ok,t212906_ok]
  decide +kernel
def t193724 : CertTree := (.advance 8 10 t212903)
theorem t193724_ok : checkTreeNode 11 72 13 [1,5,3,0,12,4,10,7,11,2] [] [] t193724 = true := by
  dsimp only [t193724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212903_ok]
  decide +kernel
def t193723 : CertTree := (.conflictDup 1 4 7 10)
theorem t193723_ok : checkTreeNode 11 72 13 [1,5,3,12,0,4,10,7,11,2] [] [] t193723 = true := by
  decide +kernel
def t193722 : CertTree := (.dual 5 [(1,p 0xf24420c2104),(1,p 0x6922106)] [])
theorem t193722_ok : checkTreeNode 11 72 13 [1,5,3,0,0,4,10,7,11,2] [12] [] t193722 = true := by
  decide +kernel
def t193721 : CertTree := (.conflictDup 5 7 8 10)
theorem t193721_ok : checkTreeNode 11 72 13 [1,5,3,0,11,4,10,7,12,2] [] [] t193721 = true := by
  decide +kernel
def t193720 : CertTree := (.conflictDup 0 4 5 8)
theorem t193720_ok : checkTreeNode 11 72 13 [1,5,3,12,11,4,10,7,0,2] [] [] t193720 = true := by
  decide +kernel
def t193719 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193719_ok : checkTreeNode 11 72 13 [1,5,3,0,11,4,10,7,0,2] [12] [] t193719 = true := by
  decide +kernel
def t193718 : CertTree := (.advance 8 10 t212902)
theorem t193718_ok : checkTreeNode 11 72 13 [1,5,3,0,10,4,12,7,11,2] [] [] t193718 = true := by
  dsimp only [t193718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212902_ok]
  decide +kernel
def t193717 : CertTree := (.conflictDup 1 4 7 10)
theorem t193717_ok : checkTreeNode 11 72 13 [1,5,3,12,10,4,0,7,11,2] [] [] t193717 = true := by
  decide +kernel
def t193716 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t193716_ok : checkTreeNode 11 72 13 [1,5,3,0,10,4,0,7,11,2] [12] [] t193716 = true := by
  decide +kernel
def t193715 : CertTree := (.conflictDup 4 6 8 10)
theorem t193715_ok : checkTreeNode 11 72 13 [1,5,3,0,10,4,11,7,12,2] [] [] t193715 = true := by
  decide +kernel
def t193714 : CertTree := (.conflictDup 3 5 5 8)
theorem t193714_ok : checkTreeNode 11 72 13 [1,5,3,12,10,4,11,7,0,2] [] [] t193714 = true := by
  decide +kernel
def t193713 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193713_ok : checkTreeNode 11 72 13 [1,5,3,0,10,4,11,7,0,2] [12] [] t193713 = true := by
  decide +kernel
def t193712 : CertTree := (.conflictDup 3 5 7 10)
theorem t193712_ok : checkTreeNode 11 72 13 [1,5,3,10,11,4,0,7,12,2] [] [] t193712 = true := by
  decide +kernel
def t193711 : CertTree := (.conflictDup 0 4 6 8)
theorem t193711_ok : checkTreeNode 11 72 13 [1,5,3,10,11,4,12,7,0,2] [] [] t193711 = true := by
  decide +kernel
def t193710 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193710_ok : checkTreeNode 11 72 13 [1,5,3,10,11,4,0,7,0,2] [12] [] t193710 = true := by
  decide +kernel
def t193709 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t193709_ok : checkTreeNode 11 72 13 [1,5,3,0,7,4,0,10,12,2] [] [] t193709 = true := by
  decide +kernel
def t193708 : CertTree := (.branch false t212899 [(3,t212900),(8,t212901)])
theorem t193708_ok : checkTreeNode 11 72 13 [1,5,3,0,7,4,12,10,0,2] [] [] t193708 = true := by
  dsimp only [t193708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212899_ok,t212900_ok,t212901_ok]
  decide +kernel
def t193707 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(1666,p 0xa4a439ce)] [])
theorem t193707_ok : checkTreeNode 11 72 13 [1,5,3,12,7,4,0,10,0,2] [] [] t193707 = true := by
  decide +kernel
def t193706 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t193706_ok : checkTreeNode 11 72 13 [1,5,3,0,7,4,0,10,0,2] [12] [] t193706 = true := by
  decide +kernel
def t193705 : CertTree := (.branch false t212896 [(3,t212897),(5,t212898)])
theorem t193705_ok : checkTreeNode 11 72 13 [1,8,3,0,4,0,6,10,5,2] [] [] t193705 = true := by
  dsimp only [t193705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212896_ok,t212897_ok,t212898_ok]
  decide +kernel
def t193704 : CertTree := (.branch false t212893 [(3,t212894),(7,t212895)])
theorem t193704_ok : checkTreeNode 11 72 13 [1,8,3,0,4,10,6,0,5,2] [] [] t193704 = true := by
  dsimp only [t193704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212893_ok,t212894_ok,t212895_ok]
  decide +kernel
def t193703 : CertTree := (.advance 2 4 t212892)
theorem t193703_ok : checkTreeNode 11 72 13 [1,8,3,10,4,0,6,0,5,2] [] [] t193703 = true := by
  dsimp only [t193703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212892_ok]
  decide +kernel
def t193702 : CertTree := (.branch false t212889 [(1,t212890),(6,t212891)])
theorem t193702_ok : checkTreeNode 11 72 13 [1,0,3,8,4,6,0,9,5,2] [] [] t193702 = true := by
  dsimp only [t193702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212889_ok,t212890_ok,t212891_ok]
  decide +kernel
def t193701 : CertTree := (.branch false t212885 [(3,t212886),(6,t212887),(7,t212888)])
theorem t193701_ok : checkTreeNode 11 72 13 [1,8,3,0,4,6,0,0,5,2] [] [] t193701 = true := by
  dsimp only [t193701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212885_ok,t212886_ok,t212887_ok,t212888_ok]
  decide +kernel
def t193700 : CertTree := (.conflictDup 4 6 7 9)
theorem t193700_ok : checkTreeNode 11 72 13 [1,0,3,6,4,12,8,11,5,2] [] [] t193700 = true := by
  decide +kernel
def t193699 : CertTree := (.conflictDup 0 3 7 9)
theorem t193699_ok : checkTreeNode 11 72 13 [1,12,3,6,4,0,8,11,5,2] [] [] t193699 = true := by
  decide +kernel
def t193698 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t193698_ok : checkTreeNode 11 72 13 [1,0,3,6,4,0,8,11,5,2] [12] [] t193698 = true := by
  decide +kernel
def t193697 : CertTree := (.conflictDup 5 7 7 10)
theorem t193697_ok : checkTreeNode 11 72 13 [1,0,3,6,4,11,8,12,5,2] [] [] t193697 = true := by
  decide +kernel
def t193696 : CertTree := (.conflictDup 1 3 4 6)
theorem t193696_ok : checkTreeNode 11 72 13 [1,12,3,6,4,11,8,0,5,2] [] [] t193696 = true := by
  decide +kernel
def t193695 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193695_ok : checkTreeNode 11 72 13 [1,0,3,6,4,11,8,0,5,2] [12] [] t193695 = true := by
  decide +kernel
def t193694 : CertTree := (.advance 2 5 t212884)
theorem t193694_ok : checkTreeNode 11 72 13 [1,0,3,6,4,8,11,0,5,2] [] [] t193694 = true := by
  dsimp only [t193694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212884_ok]
  decide +kernel
def t164726 : CertTree := (.conflictDup 2 6 6 9)
theorem t164726_ok : checkTreeNode 11 72 12 [1,0,3,11,5,4,10,7,6,2] [] [] t164726 = true := by
  decide +kernel
def t164725 : CertTree := (.conflictDup 0 3 7 10)
theorem t164725_ok : checkTreeNode 11 72 12 [1,11,3,0,5,4,10,7,6,2] [] [] t164725 = true := by
  decide +kernel
def t164724 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t164724_ok : checkTreeNode 11 72 12 [1,0,3,0,5,4,10,7,6,2] [11] [] t164724 = true := by
  decide +kernel
def t164723 : CertTree := (.branch false t193738 [(1,t193739),(7,t193740)])
theorem t164723_ok : checkTreeNode 11 72 12 [1,0,3,10,5,4,7,0,6,2] [] [] t164723 = true := by
  dsimp only [t164723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193738_ok,t193739_ok,t193740_ok]
  decide +kernel
def t164722 : CertTree := (.branch false t193734 [(3,t193735),(6,t193736),(8,t193737)])
theorem t164722_ok : checkTreeNode 11 72 12 [1,7,3,0,5,4,0,6,0,2] [] [] t164722 = true := by
  dsimp only [t164722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193734_ok,t193735_ok,t193736_ok,t193737_ok]
  decide +kernel
def t164721 : CertTree := (.conflictDup 4 6 7 10)
theorem t164721_ok : checkTreeNode 11 72 12 [1,0,3,5,11,4,10,6,7,2] [] [] t164721 = true := by
  decide +kernel
def t164720 : CertTree := (.conflictDup 0 3 7 10)
theorem t164720_ok : checkTreeNode 11 72 12 [1,11,3,5,0,4,10,6,7,2] [] [] t164720 = true := by
  decide +kernel
def t164719 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164719_ok : checkTreeNode 11 72 12 [1,0,3,5,0,4,10,6,7,2] [11] [] t164719 = true := by
  decide +kernel
def t164718 : CertTree := (.branch false t193731 [(1,t193732),(4,t193733)])
theorem t164718_ok : checkTreeNode 11 72 12 [1,0,3,5,0,4,6,11,7,2] [] [] t164718 = true := by
  dsimp only [t164718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193731_ok,t193732_ok,t193733_ok]
  decide +kernel
def t164717 : CertTree := (.branch false t193728 [(1,t193729),(7,t193730)])
theorem t164717_ok : checkTreeNode 11 72 12 [1,0,3,5,11,4,6,0,7,2] [] [] t164717 = true := by
  dsimp only [t164717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193728_ok,t193729_ok,t193730_ok]
  decide +kernel
def t164716 : CertTree := (.advance 0 2 t193727)
theorem t164716_ok : checkTreeNode 11 72 12 [1,11,3,5,0,4,6,0,7,2] [] [] t164716 = true := by
  dsimp only [t164716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193727_ok]
  decide +kernel
def t164715 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t164715_ok : checkTreeNode 11 72 12 [1,0,3,5,0,4,6,0,7,2] [11] [] t164715 = true := by
  decide +kernel
def t164714 : CertTree := (.advance 8 10 t193726)
theorem t164714_ok : checkTreeNode 11 72 12 [1,5,3,0,0,4,11,7,10,2] [] [] t164714 = true := by
  dsimp only [t164714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193726_ok]
  decide +kernel
def t164713 : CertTree := (.advance 8 10 t193725)
theorem t164713_ok : checkTreeNode 11 72 12 [1,5,3,0,11,4,0,7,10,2] [] [] t164713 = true := by
  dsimp only [t164713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193725_ok]
  decide +kernel
def t164712 : CertTree := (.conflictDup 1 4 7 10)
theorem t164712_ok : checkTreeNode 11 72 12 [1,5,3,11,0,4,0,7,10,2] [] [] t164712 = true := by
  decide +kernel
def t164711 : CertTree := (.dual 10000 [(294,p 0x151ce61e58a41852082102),(1471,p 0x88e730f2c420c2104),(588,p 0x78e730d24420c2104),(294,p 0x1ce7162108),(882,p 0x739c294a)] [])
theorem t164711_ok : checkTreeNode 11 72 12 [1,5,3,0,0,4,0,7,10,2] [11] [] t164711 = true := by
  decide +kernel
def t164710 : CertTree := (.branch false t193722 [(3,t193723),(4,t193724)])
theorem t164710_ok : checkTreeNode 11 72 12 [1,5,3,0,0,4,10,7,11,2] [] [] t164710 = true := by
  dsimp only [t164710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193722_ok,t193723_ok,t193724_ok]
  decide +kernel
def t164709 : CertTree := (.branch false t193719 [(3,t193720),(8,t193721)])
theorem t164709_ok : checkTreeNode 11 72 12 [1,5,3,0,11,4,10,7,0,2] [] [] t164709 = true := by
  dsimp only [t164709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193719_ok,t193720_ok,t193721_ok]
  decide +kernel
def t164708 : CertTree := (.conflictDup 2 4 5 7)
theorem t164708_ok : checkTreeNode 11 72 12 [1,5,3,11,0,4,10,7,0,2] [] [] t164708 = true := by
  decide +kernel
def t164707 : CertTree := (.dual 16 [(1,p 0x54a4a04a4e25261e68c41862082102),(1,p 0xa94940f24420c2104),(1,p 0xa94940d24420c2104),(1,p 0xa4a4314a)] [])
theorem t164707_ok : checkTreeNode 11 72 12 [1,5,3,0,0,4,10,7,0,2] [11] [] t164707 = true := by
  decide +kernel
def t164706 : CertTree := (.branch false t193716 [(3,t193717),(6,t193718)])
theorem t164706_ok : checkTreeNode 11 72 12 [1,5,3,0,10,4,0,7,11,2] [] [] t164706 = true := by
  dsimp only [t164706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193716_ok,t193717_ok,t193718_ok]
  decide +kernel
def t164705 : CertTree := (.branch false t193713 [(3,t193714),(8,t193715)])
theorem t164705_ok : checkTreeNode 11 72 12 [1,5,3,0,10,4,11,7,0,2] [] [] t164705 = true := by
  dsimp only [t164705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193713_ok,t193714_ok,t193715_ok]
  decide +kernel
def t164704 : CertTree := (.conflictDup 2 4 4 6)
theorem t164704_ok : checkTreeNode 11 72 12 [1,5,3,11,10,4,0,7,0,2] [] [] t164704 = true := by
  decide +kernel
def t164703 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t164703_ok : checkTreeNode 11 72 12 [1,5,3,0,10,4,0,7,0,2] [11] [] t164703 = true := by
  decide +kernel
def t164702 : CertTree := (.conflictDup 2 4 8 10)
theorem t164702_ok : checkTreeNode 11 72 12 [1,5,3,10,0,4,0,7,11,2] [] [] t164702 = true := by
  decide +kernel
def t164701 : CertTree := (.conflictDup 1 4 6 8)
theorem t164701_ok : checkTreeNode 11 72 12 [1,5,3,10,0,4,11,7,0,2] [] [] t164701 = true := by
  decide +kernel
def t164700 : CertTree := (.branch false t193710 [(6,t193711),(8,t193712)])
theorem t164700_ok : checkTreeNode 11 72 12 [1,5,3,10,11,4,0,7,0,2] [] [] t164700 = true := by
  dsimp only [t164700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193710_ok,t193711_ok,t193712_ok]
  decide +kernel
def t164699 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t164699_ok : checkTreeNode 11 72 12 [1,5,3,10,0,4,0,7,0,2] [11] [] t164699 = true := by
  decide +kernel
def t164698 : CertTree := (.branch false t193706 [(3,t193707),(6,t193708),(8,t193709)])
theorem t164698_ok : checkTreeNode 11 72 12 [1,5,3,0,7,4,0,10,0,2] [] [] t164698 = true := by
  dsimp only [t164698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193706_ok,t193707_ok,t193708_ok,t193709_ok]
  decide +kernel
def t164697 : CertTree := (.advance 0 3 t193705)
theorem t164697_ok : checkTreeNode 11 72 12 [1,8,3,0,4,0,6,10,5,2] [] [] t164697 = true := by
  dsimp only [t164697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193705_ok]
  decide +kernel
def t164696 : CertTree := (.advance 0 3 t193704)
theorem t164696_ok : checkTreeNode 11 72 12 [1,8,3,0,4,10,6,0,5,2] [] [] t164696 = true := by
  dsimp only [t164696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193704_ok]
  decide +kernel
def t164695 : CertTree := (.advance 0 3 t193703)
theorem t164695_ok : checkTreeNode 11 72 12 [1,8,3,10,4,0,6,0,5,2] [] [] t164695 = true := by
  dsimp only [t164695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193703_ok]
  decide +kernel
def t164694 : CertTree := (.conflictDup 4 7 7 10)
theorem t164694_ok : checkTreeNode 11 72 12 [1,0,3,9,4,6,8,11,5,2] [] [] t164694 = true := by
  decide +kernel
def t164693 : CertTree := (.conflictDup 1 3 5 7)
theorem t164693_ok : checkTreeNode 11 72 12 [1,11,3,9,4,6,8,0,5,2] [] [] t164693 = true := by
  decide +kernel
def t164692 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164692_ok : checkTreeNode 11 72 12 [1,0,3,9,4,6,8,0,5,2] [11] [] t164692 = true := by
  decide +kernel
def t164691 : CertTree := (.advance 3 5 t193702)
theorem t164691_ok : checkTreeNode 11 72 12 [1,0,3,8,4,6,0,9,5,2] [] [] t164691 = true := by
  dsimp only [t164691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193702_ok]
  decide +kernel
def t164690 : CertTree := (.advance 0 3 t193701)
theorem t164690_ok : checkTreeNode 11 72 12 [1,8,3,0,4,6,0,0,5,2] [] [] t164690 = true := by
  dsimp only [t164690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193701_ok]
  decide +kernel
def t164689 : CertTree := (.branch false t193698 [(1,t193699),(5,t193700)])
theorem t164689_ok : checkTreeNode 11 72 12 [1,0,3,6,4,0,8,11,5,2] [] [] t164689 = true := by
  dsimp only [t164689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193698_ok,t193699_ok,t193700_ok]
  decide +kernel
def t164688 : CertTree := (.branch false t193695 [(1,t193696),(7,t193697)])
theorem t164688_ok : checkTreeNode 11 72 12 [1,0,3,6,4,11,8,0,5,2] [] [] t164688 = true := by
  dsimp only [t164688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193695_ok,t193696_ok,t193697_ok]
  decide +kernel
def t164687 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t164687_ok : checkTreeNode 11 72 12 [1,11,3,6,4,0,8,0,5,2] [] [] t164687 = true := by
  decide +kernel
def t164686 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t164686_ok : checkTreeNode 11 72 12 [1,0,3,6,4,0,8,0,5,2] [11] [] t164686 = true := by
  decide +kernel
def t164685 : CertTree := (.conflictDup 3 6 7 10)
theorem t164685_ok : checkTreeNode 11 72 12 [1,0,3,6,4,8,0,11,5,2] [] [] t164685 = true := by
  decide +kernel
def t164684 : CertTree := (.advance 4 6 t193694)
theorem t164684_ok : checkTreeNode 11 72 12 [1,0,3,6,4,8,11,0,5,2] [] [] t164684 = true := by
  dsimp only [t164684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193694_ok]
  decide +kernel
def t164683 : CertTree := (.conflictDup 0 2 4 6)
theorem t164683_ok : checkTreeNode 11 72 12 [1,11,3,6,4,8,0,0,5,2] [] [] t164683 = true := by
  decide +kernel
def t164682 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t164682_ok : checkTreeNode 11 72 12 [1,0,3,6,4,8,0,0,5,2] [11] [] t164682 = true := by
  decide +kernel
def t128135 : CertTree := (.branch false t164724 [(1,t164725),(3,t164726)])
theorem t128135_ok : checkTreeNode 11 72 11 [1,0,3,0,5,4,10,7,6,2] [] [] t128135 = true := by
  dsimp only [t128135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164724_ok,t164725_ok,t164726_ok]
  decide +kernel
def t128134 : CertTree := (.conflictDup 3 5 7 10)
theorem t128134_ok : checkTreeNode 11 72 11 [1,0,3,10,5,4,0,7,6,2] [] [] t128134 = true := by
  decide +kernel
def t128133 : CertTree := (.conflictDup 1 3 7 9)
theorem t128133_ok : checkTreeNode 11 72 11 [1,10,3,0,5,4,0,7,6,2] [] [] t128133 = true := by
  decide +kernel
def t128132 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t128132_ok : checkTreeNode 11 72 11 [1,0,3,0,5,4,0,7,6,2] [10] [] t128132 = true := by
  decide +kernel
def t128131 : CertTree := (.conflictDup 4 7 7 9)
theorem t128131_ok : checkTreeNode 11 72 11 [1,0,3,0,5,4,7,10,6,2] [] [] t128131 = true := by
  decide +kernel
def t128130 : CertTree := (.advance 5 7 t164723)
theorem t128130_ok : checkTreeNode 11 72 11 [1,0,3,10,5,4,7,0,6,2] [] [] t128130 = true := by
  dsimp only [t128130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164723_ok]
  decide +kernel
def t128129 : CertTree := (.conflictDup 0 2 5 7)
theorem t128129_ok : checkTreeNode 11 72 11 [1,10,3,0,5,4,7,0,6,2] [] [] t128129 = true := by
  decide +kernel
def t128128 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t128128_ok : checkTreeNode 11 72 11 [1,0,3,0,5,4,7,0,6,2] [10] [] t128128 = true := by
  decide +kernel
def t128127 : CertTree := (.advance 0 3 t164722)
theorem t128127_ok : checkTreeNode 11 72 11 [1,7,3,0,5,4,0,6,0,2] [] [] t128127 = true := by
  dsimp only [t128127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164722_ok]
  decide +kernel
def t128126 : CertTree := (.branch false t164719 [(1,t164720),(4,t164721)])
theorem t128126_ok : checkTreeNode 11 72 11 [1,0,3,5,0,4,10,6,7,2] [] [] t128126 = true := by
  dsimp only [t128126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164719_ok,t164720_ok,t164721_ok]
  decide +kernel
def t128125 : CertTree := (.conflictDup 3 5 7 10)
theorem t128125_ok : checkTreeNode 11 72 11 [1,0,3,5,10,4,0,6,7,2] [] [] t128125 = true := by
  decide +kernel
def t128124 : CertTree := (.conflictDup 1 3 7 9)
theorem t128124_ok : checkTreeNode 11 72 11 [1,10,3,5,0,4,0,6,7,2] [] [] t128124 = true := by
  decide +kernel
def t128123 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128123_ok : checkTreeNode 11 72 11 [1,0,3,5,0,4,0,6,7,2] [10] [] t128123 = true := by
  decide +kernel
def t128122 : CertTree := (.branch false t164715 [(1,t164716),(4,t164717),(7,t164718)])
theorem t128122_ok : checkTreeNode 11 72 11 [1,0,3,5,0,4,6,0,7,2] [] [] t128122 = true := by
  dsimp only [t128122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164715_ok,t164716_ok,t164717_ok,t164718_ok]
  decide +kernel
def t128121 : CertTree := (.branch false t164711 [(3,t164712),(4,t164713),(6,t164714)])
theorem t128121_ok : checkTreeNode 11 72 11 [1,5,3,0,0,4,0,7,10,2] [] [] t128121 = true := by
  dsimp only [t128121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164711_ok,t164712_ok,t164713_ok,t164714_ok]
  decide +kernel
def t128120 : CertTree := (.branch false t164707 [(3,t164708),(4,t164709),(8,t164710)])
theorem t128120_ok : checkTreeNode 11 72 11 [1,5,3,0,0,4,10,7,0,2] [] [] t128120 = true := by
  dsimp only [t128120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164707_ok,t164708_ok,t164709_ok,t164710_ok]
  decide +kernel
def t128119 : CertTree := (.branch false t164703 [(3,t164704),(6,t164705),(8,t164706)])
theorem t128119_ok : checkTreeNode 11 72 11 [1,5,3,0,10,4,0,7,0,2] [] [] t128119 = true := by
  dsimp only [t128119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164703_ok,t164704_ok,t164705_ok,t164706_ok]
  decide +kernel
def t128118 : CertTree := (.branch false t164699 [(4,t164700),(6,t164701),(8,t164702)])
theorem t128118_ok : checkTreeNode 11 72 11 [1,5,3,10,0,4,0,7,0,2] [] [] t128118 = true := by
  dsimp only [t128118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164699_ok,t164700_ok,t164701_ok,t164702_ok]
  decide +kernel
def t128117 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t128117_ok : checkTreeNode 11 72 11 [1,5,3,0,0,4,0,7,0,2] [10] [] t128117 = true := by
  decide +kernel
def t128116 : CertTree := (.dual 2 [(1,p 0x111ce7122106),(1,p 0x2239ce)] [])
theorem t128116_ok : checkTreeNode 11 72 11 [1,5,3,0,7,4,0,0,10,2] [] [] t128116 = true := by
  decide +kernel
def t128115 : CertTree := (.advance 4 6 t164698)
theorem t128115_ok : checkTreeNode 11 72 11 [1,5,3,0,7,4,0,10,0,2] [] [] t128115 = true := by
  dsimp only [t128115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164698_ok]
  decide +kernel
def t128114 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t128114_ok : checkTreeNode 11 72 11 [1,5,3,0,7,4,10,0,0,2] [] [] t128114 = true := by
  decide +kernel
def t128113 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t128113_ok : checkTreeNode 11 72 11 [1,5,3,10,7,4,0,0,0,2] [] [] t128113 = true := by
  decide +kernel
def t128112 : CertTree := (.dual 8 [(1,p 0xaaaa90730739468a41842082102),(1,p 0x1544739c2108)] [])
theorem t128112_ok : checkTreeNode 11 72 11 [1,5,3,0,7,4,0,0,0,2] [10] [] t128112 = true := by
  decide +kernel
def t128111 : CertTree := (.conflictDup 2 4 7 10)
theorem t128111_ok : checkTreeNode 11 72 11 [1,0,3,10,4,8,9,6,5,2] [] [] t128111 = true := by
  decide +kernel
def t128110 : CertTree := (.conflictDup 1 3 7 10)
theorem t128110_ok : checkTreeNode 11 72 11 [1,10,3,0,4,8,9,6,5,2] [] [] t128110 = true := by
  decide +kernel
def t128109 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t128109_ok : checkTreeNode 11 72 11 [1,0,3,0,4,8,9,6,5,2] [10] [] t128109 = true := by
  decide +kernel
def t128108 : CertTree := (.advance 1 3 t164697)
theorem t128108_ok : checkTreeNode 11 72 11 [1,8,3,0,4,0,6,10,5,2] [] [] t128108 = true := by
  dsimp only [t128108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164697_ok]
  decide +kernel
def t128107 : CertTree := (.advance 1 3 t164696)
theorem t128107_ok : checkTreeNode 11 72 11 [1,8,3,0,4,10,6,0,5,2] [] [] t128107 = true := by
  dsimp only [t128107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164696_ok]
  decide +kernel
def t128106 : CertTree := (.advance 1 3 t164695)
theorem t128106_ok : checkTreeNode 11 72 11 [1,8,3,10,4,0,6,0,5,2] [] [] t128106 = true := by
  dsimp only [t128106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164695_ok]
  decide +kernel
def t128105 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t128105_ok : checkTreeNode 11 72 11 [1,8,3,0,4,0,6,0,5,2] [10] [] t128105 = true := by
  decide +kernel
def t128104 : CertTree := (.branch false t164692 [(1,t164693),(7,t164694)])
theorem t128104_ok : checkTreeNode 11 72 11 [1,0,3,9,4,6,8,0,5,2] [] [] t128104 = true := by
  dsimp only [t128104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164692_ok,t164693_ok,t164694_ok]
  decide +kernel
def t128103 : CertTree := (.advance 2 4 t164691)
theorem t128103_ok : checkTreeNode 11 72 11 [1,0,3,8,4,6,0,9,5,2] [] [] t128103 = true := by
  dsimp only [t128103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164691_ok]
  decide +kernel
def t128102 : CertTree := (.advance 1 3 t164690)
theorem t128102_ok : checkTreeNode 11 72 11 [1,8,3,0,4,6,0,0,5,2] [] [] t128102 = true := by
  dsimp only [t128102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164690_ok]
  decide +kernel
def t128101 : CertTree := (.branch false t164686 [(1,t164687),(5,t164688),(7,t164689)])
theorem t128101_ok : checkTreeNode 11 72 11 [1,0,3,6,4,0,8,0,5,2] [] [] t128101 = true := by
  dsimp only [t128101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164686_ok,t164687_ok,t164688_ok,t164689_ok]
  decide +kernel
def t128100 : CertTree := (.branch false t164682 [(1,t164683),(6,t164684),(7,t164685)])
theorem t128100_ok : checkTreeNode 11 72 11 [1,0,3,6,4,8,0,0,5,2] [] [] t128100 = true := by
  dsimp only [t128100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164682_ok,t164683_ok,t164684_ok,t164685_ok]
  decide +kernel
def t88652 : CertTree := (.branch false t128132 [(1,t128133),(3,t128134),(6,t128135)])
theorem t88652_ok : checkTreeNode 11 72 10 [1,0,3,0,5,4,0,7,6,2] [] [] t88652 = true := by
  dsimp only [t88652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128132_ok,t128133_ok,t128134_ok,t128135_ok]
  decide +kernel
def t88651 : CertTree := (.branch false t128128 [(1,t128129),(3,t128130),(7,t128131)])
theorem t88651_ok : checkTreeNode 11 72 10 [1,0,3,0,5,4,7,0,6,2] [] [] t88651 = true := by
  dsimp only [t88651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128128_ok,t128129_ok,t128130_ok,t128131_ok]
  decide +kernel
def t88650 : CertTree := (.advance 1 3 t128127)
theorem t88650_ok : checkTreeNode 11 72 10 [1,7,3,0,5,4,0,6,0,2] [] [] t88650 = true := by
  dsimp only [t88650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128127_ok]
  decide +kernel
def t88649 : CertTree := (.branch false t128123 [(1,t128124),(4,t128125),(6,t128126)])
theorem t88649_ok : checkTreeNode 11 72 10 [1,0,3,5,0,4,0,6,7,2] [] [] t88649 = true := by
  dsimp only [t88649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128123_ok,t128124_ok,t128125_ok,t128126_ok]
  decide +kernel
def t88648 : CertTree := (.conflictDup 5 7 8 10)
theorem t88648_ok : checkTreeNode 11 72 10 [1,0,3,5,0,4,7,6,9,2] [] [] t88648 = true := by
  decide +kernel
def t88647 : CertTree := (.conflictDup 4 6 6 8)
theorem t88647_ok : checkTreeNode 11 72 10 [1,0,3,5,9,4,7,6,0,2] [] [] t88647 = true := by
  decide +kernel
def t88646 : CertTree := (.conflictDup 0 3 6 8)
theorem t88646_ok : checkTreeNode 11 72 10 [1,9,3,5,0,4,7,6,0,2] [] [] t88646 = true := by
  decide +kernel
def t88645 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88645_ok : checkTreeNode 11 72 10 [1,0,3,5,0,4,7,6,0,2] [9] [] t88645 = true := by
  decide +kernel
def t88644 : CertTree := (.advance 5 7 t128122)
theorem t88644_ok : checkTreeNode 11 72 10 [1,0,3,5,0,4,6,0,7,2] [] [] t88644 = true := by
  dsimp only [t88644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128122_ok]
  decide +kernel
def t88643 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t88643_ok : checkTreeNode 11 72 10 [1,0,3,5,0,4,6,7,9,2] [] [] t88643 = true := by
  decide +kernel
def t88642 : CertTree := (.conflictDup 4 6 6 8)
theorem t88642_ok : checkTreeNode 11 72 10 [1,0,3,5,9,4,6,7,0,2] [] [] t88642 = true := by
  decide +kernel
def t88641 : CertTree := (.conflictDup 0 3 6 8)
theorem t88641_ok : checkTreeNode 11 72 10 [1,9,3,5,0,4,6,7,0,2] [] [] t88641 = true := by
  decide +kernel
def t88640 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88640_ok : checkTreeNode 11 72 10 [1,0,3,5,0,4,6,7,0,2] [9] [] t88640 = true := by
  decide +kernel
def t88639 : CertTree := (.branch false t128117 [(3,t128118),(4,t128119),(6,t128120),(8,t128121)])
theorem t88639_ok : checkTreeNode 11 72 10 [1,5,3,0,0,4,0,7,0,2] [] [] t88639 = true := by
  dsimp only [t88639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128117_ok,t128118_ok,t128119_ok,t128120_ok,t128121_ok]
  decide +kernel
def t88638 : CertTree := (.branch false t128112 [(3,t128113),(6,t128114),(7,t128115),(8,t128116)])
theorem t88638_ok : checkTreeNode 11 72 10 [1,5,3,0,7,4,0,0,0,2] [] [] t88638 = true := by
  dsimp only [t88638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128112_ok,t128113_ok,t128114_ok,t128115_ok,t128116_ok]
  decide +kernel
def t88637 : CertTree := (.conflictDup 4 6 7 10)
theorem t88637_ok : checkTreeNode 11 72 10 [1,0,3,0,4,9,8,6,5,2] [] [] t88637 = true := by
  decide +kernel
def t88636 : CertTree := (.conflictDup 3 5 7 10)
theorem t88636_ok : checkTreeNode 11 72 10 [1,0,3,9,4,0,8,6,5,2] [] [] t88636 = true := by
  decide +kernel
def t88635 : CertTree := (.conflictDup 0 3 7 10)
theorem t88635_ok : checkTreeNode 11 72 10 [1,9,3,0,4,0,8,6,5,2] [] [] t88635 = true := by
  decide +kernel
def t88634 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88634_ok : checkTreeNode 11 72 10 [1,0,3,0,4,0,8,6,5,2] [9] [] t88634 = true := by
  decide +kernel
def t88633 : CertTree := (.branch false t128109 [(1,t128110),(3,t128111)])
theorem t88633_ok : checkTreeNode 11 72 10 [1,0,3,0,4,8,9,6,5,2] [] [] t88633 = true := by
  dsimp only [t88633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128109_ok,t128110_ok,t128111_ok]
  decide +kernel
def t88632 : CertTree := (.conflictDup 3 5 7 10)
theorem t88632_ok : checkTreeNode 11 72 10 [1,0,3,9,4,8,0,6,5,2] [] [] t88632 = true := by
  decide +kernel
def t88631 : CertTree := (.conflictDup 0 3 7 10)
theorem t88631_ok : checkTreeNode 11 72 10 [1,9,3,0,4,8,0,6,5,2] [] [] t88631 = true := by
  decide +kernel
def t88630 : CertTree := (.dual 16 [(1,p 0x1520e60e728b14830e1882),(3,p 0x88e730b14830e1882)] [])
theorem t88630_ok : checkTreeNode 11 72 10 [1,0,3,0,4,8,0,6,5,2] [9] [] t88630 = true := by
  decide +kernel
def t88629 : CertTree := (.conflictDup 5 7 7 10)
theorem t88629_ok : checkTreeNode 11 72 10 [1,0,3,0,4,9,6,8,5,2] [] [] t88629 = true := by
  decide +kernel
def t88628 : CertTree := (.conflictDup 3 5 7 9)
theorem t88628_ok : checkTreeNode 11 72 10 [1,0,3,9,4,0,6,8,5,2] [] [] t88628 = true := by
  decide +kernel
def t88627 : CertTree := (.conflictDup 0 3 7 9)
theorem t88627_ok : checkTreeNode 11 72 10 [1,9,3,0,4,0,6,8,5,2] [] [] t88627 = true := by
  decide +kernel
def t88626 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88626_ok : checkTreeNode 11 72 10 [1,0,3,0,4,0,6,8,5,2] [9] [] t88626 = true := by
  decide +kernel
def t88625 : CertTree := (.conflictDup 5 7 7 9)
theorem t88625_ok : checkTreeNode 11 72 10 [1,0,3,0,4,8,6,9,5,2] [] [] t88625 = true := by
  decide +kernel
def t88624 : CertTree := (.conflictDup 2 4 4 6)
theorem t88624_ok : checkTreeNode 11 72 10 [1,0,3,9,4,8,6,0,5,2] [] [] t88624 = true := by
  decide +kernel
def t88623 : CertTree := (.conflictDup 1 3 4 6)
theorem t88623_ok : checkTreeNode 11 72 10 [1,9,3,0,4,8,6,0,5,2] [] [] t88623 = true := by
  decide +kernel
def t88622 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t88622_ok : checkTreeNode 11 72 10 [1,0,3,0,4,8,6,0,5,2] [9] [] t88622 = true := by
  decide +kernel
def t88621 : CertTree := (.conflictDup 2 5 6 8)
theorem t88621_ok : checkTreeNode 11 72 10 [1,0,3,8,4,0,6,9,5,2] [] [] t88621 = true := by
  decide +kernel
def t88620 : CertTree := (.conflictDup 2 5 5 7)
theorem t88620_ok : checkTreeNode 11 72 10 [1,0,3,8,4,9,6,0,5,2] [] [] t88620 = true := by
  decide +kernel
def t88619 : CertTree := (.conflictDup 1 3 3 5)
theorem t88619_ok : checkTreeNode 11 72 10 [1,9,3,8,4,0,6,0,5,2] [] [] t88619 = true := by
  decide +kernel
def t88618 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t88618_ok : checkTreeNode 11 72 10 [1,0,3,8,4,0,6,0,5,2] [9] [] t88618 = true := by
  decide +kernel
def t88617 : CertTree := (.branch false t128105 [(3,t128106),(5,t128107),(7,t128108)])
theorem t88617_ok : checkTreeNode 11 72 10 [1,8,3,0,4,0,6,0,5,2] [] [] t88617 = true := by
  dsimp only [t88617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128105_ok,t128106_ok,t128107_ok,t128108_ok]
  decide +kernel
def t88616 : CertTree := (.conflictDup 5 7 7 10)
theorem t88616_ok : checkTreeNode 11 72 10 [1,0,3,0,4,6,9,8,5,2] [] [] t88616 = true := by
  decide +kernel
def t88615 : CertTree := (.conflictDup 3 5 7 9)
theorem t88615_ok : checkTreeNode 11 72 10 [1,0,3,9,4,6,0,8,5,2] [] [] t88615 = true := by
  decide +kernel
def t88614 : CertTree := (.conflictDup 0 3 7 9)
theorem t88614_ok : checkTreeNode 11 72 10 [1,9,3,0,4,6,0,8,5,2] [] [] t88614 = true := by
  decide +kernel
def t88613 : CertTree := (.dual 16 [(1,p 0x1520e60e728b14830e1882),(3,p 0x88e730b14830e1882)] [])
theorem t88613_ok : checkTreeNode 11 72 10 [1,0,3,0,4,6,0,8,5,2] [9] [] t88613 = true := by
  decide +kernel
def t88612 : CertTree := (.conflictDup 5 7 7 9)
theorem t88612_ok : checkTreeNode 11 72 10 [1,0,3,0,4,6,8,9,5,2] [] [] t88612 = true := by
  decide +kernel
def t88611 : CertTree := (.advance 4 6 t128104)
theorem t88611_ok : checkTreeNode 11 72 10 [1,0,3,9,4,6,8,0,5,2] [] [] t88611 = true := by
  dsimp only [t88611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128104_ok]
  decide +kernel
def t88610 : CertTree := (.conflictDup 0 2 4 6)
theorem t88610_ok : checkTreeNode 11 72 10 [1,9,3,0,4,6,8,0,5,2] [] [] t88610 = true := by
  decide +kernel
def t88609 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t88609_ok : checkTreeNode 11 72 10 [1,0,3,0,4,6,8,0,5,2] [9] [] t88609 = true := by
  decide +kernel
def t88608 : CertTree := (.advance 4 6 t128103)
theorem t88608_ok : checkTreeNode 11 72 10 [1,0,3,8,4,6,0,9,5,2] [] [] t88608 = true := by
  dsimp only [t88608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128103_ok]
  decide +kernel
def t88607 : CertTree := (.conflictDup 2 5 5 7)
theorem t88607_ok : checkTreeNode 11 72 10 [1,0,3,8,4,6,9,0,5,2] [] [] t88607 = true := by
  decide +kernel
def t88606 : CertTree := (.conflictDup 0 2 4 6)
theorem t88606_ok : checkTreeNode 11 72 10 [1,9,3,8,4,6,0,0,5,2] [] [] t88606 = true := by
  decide +kernel
def t88605 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t88605_ok : checkTreeNode 11 72 10 [1,0,3,8,4,6,0,0,5,2] [9] [] t88605 = true := by
  decide +kernel
def t88604 : CertTree := (.advance 4 6 t128102)
theorem t88604_ok : checkTreeNode 11 72 10 [1,8,3,0,4,6,0,0,5,2] [] [] t88604 = true := by
  dsimp only [t88604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128102_ok]
  decide +kernel
def t88603 : CertTree := (.advance 3 5 t128101)
theorem t88603_ok : checkTreeNode 11 72 10 [1,0,3,6,4,0,8,0,5,2] [] [] t88603 = true := by
  dsimp only [t88603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128101_ok]
  decide +kernel
def t88602 : CertTree := (.advance 3 5 t128100)
theorem t88602_ok : checkTreeNode 11 72 10 [1,0,3,6,4,8,0,0,5,2] [] [] t88602 = true := by
  dsimp only [t88602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128100_ok]
  decide +kernel
def t53164 : CertTree := (.advance 4 6 t88652)
theorem t53164_ok : checkTreeNode 11 72 9 [1,0,3,0,5,4,0,7,6,2] [] [] t53164 = true := by
  dsimp only [t53164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88652_ok]
  decide +kernel
def t53163 : CertTree := (.advance 4 6 t88651)
theorem t53163_ok : checkTreeNode 11 72 9 [1,0,3,0,5,4,7,0,6,2] [] [] t53163 = true := by
  dsimp only [t53163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88651_ok]
  decide +kernel
def t53162 : CertTree := (.conflictDup 4 7 7 10)
theorem t53162_ok : checkTreeNode 11 72 9 [1,0,3,0,5,4,7,6,8,2] [] [] t53162 = true := by
  decide +kernel
def t53161 : CertTree := (.conflictDup 3 5 6 8)
theorem t53161_ok : checkTreeNode 11 72 9 [1,0,3,8,5,4,7,6,0,2] [] [] t53161 = true := by
  decide +kernel
def t53160 : CertTree := (.conflictDup 1 3 5 7)
theorem t53160_ok : checkTreeNode 11 72 9 [1,8,3,0,5,4,7,6,0,2] [] [] t53160 = true := by
  decide +kernel
def t53159 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53159_ok : checkTreeNode 11 72 9 [1,0,3,0,5,4,7,6,0,2] [8] [] t53159 = true := by
  decide +kernel
def t53158 : CertTree := (.advance 4 6 t88650)
theorem t53158_ok : checkTreeNode 11 72 9 [1,7,3,0,5,4,0,6,0,2] [] [] t53158 = true := by
  dsimp only [t53158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88650_ok]
  decide +kernel
def t53157 : CertTree := (.conflictDup 5 7 8 10)
theorem t53157_ok : checkTreeNode 11 72 9 [1,0,3,0,5,4,6,7,8,2] [] [] t53157 = true := by
  decide +kernel
def t53156 : CertTree := (.conflictDup 3 5 6 8)
theorem t53156_ok : checkTreeNode 11 72 9 [1,0,3,8,5,4,6,7,0,2] [] [] t53156 = true := by
  decide +kernel
def t53155 : CertTree := (.conflictDup 0 2 4 6)
theorem t53155_ok : checkTreeNode 11 72 9 [1,8,3,0,5,4,6,7,0,2] [] [] t53155 = true := by
  decide +kernel
def t53154 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53154_ok : checkTreeNode 11 72 9 [1,0,3,0,5,4,6,7,0,2] [8] [] t53154 = true := by
  decide +kernel
def t53153 : CertTree := (.advance 8 10 t88649)
theorem t53153_ok : checkTreeNode 11 72 9 [1,0,3,5,0,4,0,6,7,2] [] [] t53153 = true := by
  dsimp only [t53153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88649_ok]
  decide +kernel
def t53152 : CertTree := (.branch false t88645 [(1,t88646),(4,t88647),(8,t88648)])
theorem t53152_ok : checkTreeNode 11 72 9 [1,0,3,5,0,4,7,6,0,2] [] [] t53152 = true := by
  dsimp only [t53152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88645_ok,t88646_ok,t88647_ok,t88648_ok]
  decide +kernel
def t53151 : CertTree := (.advance 8 10 t88644)
theorem t53151_ok : checkTreeNode 11 72 9 [1,0,3,5,0,4,6,0,7,2] [] [] t53151 = true := by
  dsimp only [t53151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88644_ok]
  decide +kernel
def t53150 : CertTree := (.branch false t88640 [(1,t88641),(4,t88642),(8,t88643)])
theorem t53150_ok : checkTreeNode 11 72 9 [1,0,3,5,0,4,6,7,0,2] [] [] t53150 = true := by
  dsimp only [t53150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88640_ok,t88641_ok,t88642_ok,t88643_ok]
  decide +kernel
def t53149 : CertTree := (.advance 0 3 t88639)
theorem t53149_ok : checkTreeNode 11 72 9 [1,5,3,0,0,4,0,7,0,2] [] [] t53149 = true := by
  dsimp only [t53149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88639_ok]
  decide +kernel
def t53148 : CertTree := (.advance 0 3 t88638)
theorem t53148_ok : checkTreeNode 11 72 9 [1,5,3,0,7,4,0,0,0,2] [] [] t53148 = true := by
  dsimp only [t53148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88638_ok]
  decide +kernel
def t53147 : CertTree := (.branch false t88634 [(1,t88635),(3,t88636),(5,t88637)])
theorem t53147_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,8,6,5,2] [] [] t53147 = true := by
  dsimp only [t53147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88634_ok,t88635_ok,t88636_ok,t88637_ok]
  decide +kernel
def t53146 : CertTree := (.branch false t88630 [(1,t88631),(3,t88632),(6,t88633)])
theorem t53146_ok : checkTreeNode 11 72 9 [1,0,3,0,4,8,0,6,5,2] [] [] t53146 = true := by
  dsimp only [t53146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88630_ok,t88631_ok,t88632_ok,t88633_ok]
  decide +kernel
def t53145 : CertTree := (.conflictDup 2 4 7 9)
theorem t53145_ok : checkTreeNode 11 72 9 [1,0,3,8,4,0,0,6,5,2] [] [] t53145 = true := by
  decide +kernel
def t53144 : CertTree := (.conflictDup 1 3 7 9)
theorem t53144_ok : checkTreeNode 11 72 9 [1,8,3,0,4,0,0,6,5,2] [] [] t53144 = true := by
  decide +kernel
def t53143 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t53143_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,0,6,5,2] [8] [] t53143 = true := by
  decide +kernel
def t53142 : CertTree := (.branch false t88626 [(1,t88627),(3,t88628),(5,t88629)])
theorem t53142_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,6,8,5,2] [] [] t53142 = true := by
  dsimp only [t53142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88626_ok,t88627_ok,t88628_ok,t88629_ok]
  decide +kernel
def t53141 : CertTree := (.branch false t88622 [(1,t88623),(3,t88624),(7,t88625)])
theorem t53141_ok : checkTreeNode 11 72 9 [1,0,3,0,4,8,6,0,5,2] [] [] t53141 = true := by
  dsimp only [t53141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88622_ok,t88623_ok,t88624_ok,t88625_ok]
  decide +kernel
def t53140 : CertTree := (.branch false t88618 [(1,t88619),(5,t88620),(7,t88621)])
theorem t53140_ok : checkTreeNode 11 72 9 [1,0,3,8,4,0,6,0,5,2] [] [] t53140 = true := by
  dsimp only [t53140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88618_ok,t88619_ok,t88620_ok,t88621_ok]
  decide +kernel
def t53139 : CertTree := (.advance 0 2 t88617)
theorem t53139_ok : checkTreeNode 11 72 9 [1,8,3,0,4,0,6,0,5,2] [] [] t53139 = true := by
  dsimp only [t53139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88617_ok]
  decide +kernel
def t53138 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t53138_ok : checkTreeNode 11 72 9 [1,0,3,0,4,0,6,0,5,2] [8] [] t53138 = true := by
  decide +kernel
def t53137 : CertTree := (.branch false t88613 [(1,t88614),(3,t88615),(6,t88616)])
theorem t53137_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,8,5,2] [] [] t53137 = true := by
  dsimp only [t53137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88613_ok,t88614_ok,t88615_ok,t88616_ok]
  decide +kernel
def t53136 : CertTree := (.branch false t88609 [(1,t88610),(3,t88611),(7,t88612)])
theorem t53136_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,8,0,5,2] [] [] t53136 = true := by
  dsimp only [t53136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88609_ok,t88610_ok,t88611_ok,t88612_ok]
  decide +kernel
def t53135 : CertTree := (.branch false t88605 [(1,t88606),(6,t88607),(7,t88608)])
theorem t53135_ok : checkTreeNode 11 72 9 [1,0,3,8,4,6,0,0,5,2] [] [] t53135 = true := by
  dsimp only [t53135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88605_ok,t88606_ok,t88607_ok,t88608_ok]
  decide +kernel
def t53134 : CertTree := (.advance 0 2 t88604)
theorem t53134_ok : checkTreeNode 11 72 9 [1,8,3,0,4,6,0,0,5,2] [] [] t53134 = true := by
  dsimp only [t53134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88604_ok]
  decide +kernel
def t53133 : CertTree := (.dual 10000 [(714,p 0x55524e60e728d1883122082),(1429,p 0x54f1ce60e728b10830e1882)] [])
theorem t53133_ok : checkTreeNode 11 72 9 [1,0,3,0,4,6,0,0,5,2] [8] [] t53133 = true := by
  decide +kernel
def t53132 : CertTree := (.conflictDup 2 5 7 9)
theorem t53132_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,0,8,5,2] [] [] t53132 = true := by
  decide +kernel
def t53131 : CertTree := (.advance 2 4 t88603)
theorem t53131_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,8,0,5,2] [] [] t53131 = true := by
  dsimp only [t53131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88603_ok]
  decide +kernel
def t53130 : CertTree := (.advance 2 4 t88602)
theorem t53130_ok : checkTreeNode 11 72 9 [1,0,3,6,4,8,0,0,5,2] [] [] t53130 = true := by
  dsimp only [t53130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88602_ok]
  decide +kernel
def t53129 : CertTree := (.conflictDup 0 2 2 4)
theorem t53129_ok : checkTreeNode 11 72 9 [1,8,3,6,4,0,0,0,5,2] [] [] t53129 = true := by
  decide +kernel
def t53128 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t53128_ok : checkTreeNode 11 72 9 [1,0,3,6,4,0,0,0,5,2] [8] [] t53128 = true := by
  decide +kernel
def t27185 : CertTree := (.advance 8 10 t53164)
theorem t27185_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,7,6,2] [] [] t27185 = true := by
  dsimp only [t27185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53164_ok]
  decide +kernel
def t27184 : CertTree := (.advance 8 10 t53163)
theorem t27184_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,7,0,6,2] [] [] t27184 = true := by
  dsimp only [t27184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53163_ok]
  decide +kernel
def t27183 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t27183_ok : checkTreeNode 11 72 8 [1,0,3,7,5,4,0,0,6,2] [] [] t27183 = true := by
  decide +kernel
def t27182 : CertTree := (.conflictDup 0 2 8 10)
theorem t27182_ok : checkTreeNode 11 72 8 [1,7,3,0,5,4,0,0,6,2] [] [] t27182 = true := by
  decide +kernel
def t27181 : CertTree := (.dual 10001 [(185,p 0x55528e614728f1c831a3082),(371,p 0x5511ce60e728d1883122082),(1481,p 0x5511ce60e728b10830e1882)] [])
theorem t27181_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,0,6,2] [7] [] t27181 = true := by
  decide +kernel
def t27180 : CertTree := (.conflictDup 4 6 8 10)
theorem t27180_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,6,7,2] [] [] t27180 = true := by
  decide +kernel
def t27179 : CertTree := (.branch false t53159 [(1,t53160),(3,t53161),(8,t53162)])
theorem t27179_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,7,6,0,2] [] [] t27179 = true := by
  dsimp only [t27179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53159_ok,t53160_ok,t53161_ok,t53162_ok]
  decide +kernel
def t27178 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27178_ok : checkTreeNode 11 72 8 [1,0,3,7,5,4,0,6,0,2] [] [] t27178 = true := by
  decide +kernel
def t27177 : CertTree := (.advance 0 2 t53158)
theorem t27177_ok : checkTreeNode 11 72 8 [1,7,3,0,5,4,0,6,0,2] [] [] t27177 = true := by
  dsimp only [t27177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53158_ok]
  decide +kernel
def t27176 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27176_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,0,6,0,2] [7] [] t27176 = true := by
  decide +kernel
def t27175 : CertTree := (.conflictDup 4 6 8 10)
theorem t27175_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,6,0,7,2] [] [] t27175 = true := by
  decide +kernel
def t27174 : CertTree := (.branch false t53154 [(1,t53155),(3,t53156),(8,t53157)])
theorem t27174_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,6,7,0,2] [] [] t27174 = true := by
  dsimp only [t27174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53154_ok,t53155_ok,t53156_ok,t53157_ok]
  decide +kernel
def t27173 : CertTree := (.conflictDup 2 4 5 7)
theorem t27173_ok : checkTreeNode 11 72 8 [1,0,3,7,5,4,6,0,0,2] [] [] t27173 = true := by
  decide +kernel
def t27172 : CertTree := (.conflictDup 1 3 5 7)
theorem t27172_ok : checkTreeNode 11 72 8 [1,7,3,0,5,4,6,0,0,2] [] [] t27172 = true := by
  decide +kernel
def t27171 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27171_ok : checkTreeNode 11 72 8 [1,0,3,0,5,4,6,0,0,2] [7] [] t27171 = true := by
  decide +kernel
def t27170 : CertTree := (.advance 2 4 t53153)
theorem t27170_ok : checkTreeNode 11 72 8 [1,0,3,5,0,4,0,6,7,2] [] [] t27170 = true := by
  dsimp only [t27170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53153_ok]
  decide +kernel
def t27169 : CertTree := (.advance 2 4 t53152)
theorem t27169_ok : checkTreeNode 11 72 8 [1,0,3,5,0,4,7,6,0,2] [] [] t27169 = true := by
  dsimp only [t27169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53152_ok]
  decide +kernel
def t27168 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27168_ok : checkTreeNode 11 72 8 [1,0,3,5,7,4,0,6,0,2] [] [] t27168 = true := by
  decide +kernel
def t27167 : CertTree := (.conflictDup 0 2 2 4)
theorem t27167_ok : checkTreeNode 11 72 8 [1,7,3,5,0,4,0,6,0,2] [] [] t27167 = true := by
  decide +kernel
def t27166 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27166_ok : checkTreeNode 11 72 8 [1,0,3,5,0,4,0,6,0,2] [7] [] t27166 = true := by
  decide +kernel
def t27165 : CertTree := (.advance 2 4 t53151)
theorem t27165_ok : checkTreeNode 11 72 8 [1,0,3,5,0,4,6,0,7,2] [] [] t27165 = true := by
  dsimp only [t27165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53151_ok]
  decide +kernel
def t27164 : CertTree := (.advance 2 4 t53150)
theorem t27164_ok : checkTreeNode 11 72 8 [1,0,3,5,0,4,6,7,0,2] [] [] t27164 = true := by
  dsimp only [t27164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53150_ok]
  decide +kernel
def t27163 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t27163_ok : checkTreeNode 11 72 8 [1,0,3,5,7,4,6,0,0,2] [] [] t27163 = true := by
  decide +kernel
def t27162 : CertTree := (.conflictDup 1 3 5 7)
theorem t27162_ok : checkTreeNode 11 72 8 [1,7,3,5,0,4,6,0,0,2] [] [] t27162 = true := by
  decide +kernel
def t27161 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t27161_ok : checkTreeNode 11 72 8 [1,0,3,5,0,4,6,0,0,2] [7] [] t27161 = true := by
  decide +kernel
def t27160 : CertTree := (.conflictDup 0 3 8 10)
theorem t27160_ok : checkTreeNode 11 72 8 [1,5,3,0,0,4,0,0,7,2] [] [] t27160 = true := by
  decide +kernel
def t27159 : CertTree := (.advance 1 3 t53149)
theorem t27159_ok : checkTreeNode 11 72 8 [1,5,3,0,0,4,0,7,0,2] [] [] t27159 = true := by
  dsimp only [t27159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53149_ok]
  decide +kernel
def t27158 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t27158_ok : checkTreeNode 11 72 8 [1,5,3,0,0,4,7,0,0,2] [] [] t27158 = true := by
  decide +kernel
def t27157 : CertTree := (.advance 1 3 t53148)
theorem t27157_ok : checkTreeNode 11 72 8 [1,5,3,0,7,4,0,0,0,2] [] [] t27157 = true := by
  dsimp only [t27157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53148_ok]
  decide +kernel
def t27156 : CertTree := (.dual 10000 [(1667,p 0x155511ce61a2948),(1666,p 0x154511ce61a2948)] [])
theorem t27156_ok : checkTreeNode 11 72 8 [1,5,3,7,0,4,0,0,0,2] [] [] t27156 = true := by
  decide +kernel
def t27155 : CertTree := (.dual 16 [(1,p 0x1555324e61e68c41862082102),(1,p 0xaaa890730f24420c2104),(1,p 0xaaa78e730d24420c2104),(1,p 0x5513c7398314a)] [])
theorem t27155_ok : checkTreeNode 11 72 8 [1,5,3,0,0,4,0,0,0,2] [7] [] t27155 = true := by
  decide +kernel
def t27154 : CertTree := (.branch false t53143 [(1,t53144),(3,t53145),(5,t53146),(6,t53147)])
theorem t27154_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,0,6,5,2] [] [] t27154 = true := by
  dsimp only [t27154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53143_ok,t53144_ok,t53145_ok,t53146_ok,t53147_ok]
  decide +kernel
def t27153 : CertTree := (.branch false t53138 [(1,t53139),(3,t53140),(5,t53141),(7,t53142)])
theorem t27153_ok : checkTreeNode 11 72 8 [1,0,3,0,4,0,6,0,5,2] [] [] t27153 = true := by
  dsimp only [t27153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53138_ok,t53139_ok,t53140_ok,t53141_ok,t53142_ok]
  decide +kernel
def t27152 : CertTree := (.branch false t53133 [(1,t53134),(3,t53135),(6,t53136),(7,t53137)])
theorem t27152_ok : checkTreeNode 11 72 8 [1,0,3,0,4,6,0,0,5,2] [] [] t27152 = true := by
  dsimp only [t27152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53133_ok,t53134_ok,t53135_ok,t53136_ok,t53137_ok]
  decide +kernel
def t27151 : CertTree := (.branch false t53128 [(1,t53129),(5,t53130),(6,t53131),(7,t53132)])
theorem t27151_ok : checkTreeNode 11 72 8 [1,0,3,6,4,0,0,0,5,2] [] [] t27151 = true := by
  dsimp only [t27151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53128_ok,t53129_ok,t53130_ok,t53131_ok,t53132_ok]
  decide +kernel
def t11182 : CertTree := (.branch false t27181 [(1,t27182),(3,t27183),(6,t27184),(7,t27185)])
theorem t11182_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,0,6,2] [] [] t11182 = true := by
  dsimp only [t11182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27181_ok,t27182_ok,t27183_ok,t27184_ok,t27185_ok]
  decide +kernel
def t11181 : CertTree := (.branch false t27176 [(1,t27177),(3,t27178),(6,t27179),(8,t27180)])
theorem t11181_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,6,0,2] [] [] t11181 = true := by
  dsimp only [t11181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27176_ok,t27177_ok,t27178_ok,t27179_ok,t27180_ok]
  decide +kernel
def t11180 : CertTree := (.branch false t27171 [(1,t27172),(3,t27173),(7,t27174),(8,t27175)])
theorem t11180_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,6,0,0,2] [] [] t11180 = true := by
  dsimp only [t11180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27171_ok,t27172_ok,t27173_ok,t27174_ok,t27175_ok]
  decide +kernel
def t11179 : CertTree := (.conflictDup 2 4 4 6)
theorem t11179_ok : checkTreeNode 11 72 7 [1,0,3,6,5,4,0,0,0,2] [] [] t11179 = true := by
  decide +kernel
def t11178 : CertTree := (.conflictDup 1 3 4 6)
theorem t11178_ok : checkTreeNode 11 72 7 [1,6,3,0,5,4,0,0,0,2] [] [] t11178 = true := by
  decide +kernel
def t11177 : CertTree := (.dual 10005 [(556,p 0x1555528e614728f18831a3082),(555,p 0x5553c739839ca18840e1882),(556,p 0x2aa9e39cc14840e1882)] [])
theorem t11177_ok : checkTreeNode 11 72 7 [1,0,3,0,5,4,0,0,0,2] [6] [] t11177 = true := by
  decide +kernel
def t11176 : CertTree := (.conflictDup 2 4 8 10)
theorem t11176_ok : checkTreeNode 11 72 7 [1,0,3,5,0,4,0,0,6,2] [] [] t11176 = true := by
  decide +kernel
def t11175 : CertTree := (.branch false t27166 [(1,t27167),(4,t27168),(6,t27169),(8,t27170)])
theorem t11175_ok : checkTreeNode 11 72 7 [1,0,3,5,0,4,0,6,0,2] [] [] t11175 = true := by
  dsimp only [t11175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27166_ok,t27167_ok,t27168_ok,t27169_ok,t27170_ok]
  decide +kernel
def t11174 : CertTree := (.branch false t27161 [(1,t27162),(4,t27163),(7,t27164),(8,t27165)])
theorem t11174_ok : checkTreeNode 11 72 7 [1,0,3,5,0,4,6,0,0,2] [] [] t11174 = true := by
  dsimp only [t11174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27161_ok,t27162_ok,t27163_ok,t27164_ok,t27165_ok]
  decide +kernel
def t11173 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11173_ok : checkTreeNode 11 72 7 [1,0,3,5,6,4,0,0,0,2] [] [] t11173 = true := by
  decide +kernel
def t11172 : CertTree := (.dual 16 [(2,p 0x1555120e61e3148),(1,p 0x155511ce61a2948),(1,p 0x5513c7398314a),(1,p 0x1544739c294a)] [])
theorem t11172_ok : checkTreeNode 11 72 7 [1,6,3,5,0,4,0,0,0,2] [] [] t11172 = true := by
  decide +kernel
def t11171 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t11171_ok : checkTreeNode 11 72 7 [1,0,3,5,0,4,0,0,0,2] [6] [] t11171 = true := by
  decide +kernel
def t11170 : CertTree := (.branch false t27155 [(3,t27156),(4,t27157),(6,t27158),(7,t27159),(8,t27160)])
theorem t11170_ok : checkTreeNode 11 72 7 [1,5,3,0,0,4,0,0,0,2] [] [] t11170 = true := by
  dsimp only [t11170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27155_ok,t27156_ok,t27157_ok,t27158_ok,t27159_ok,t27160_ok]
  decide +kernel
def t11169 : CertTree := (.advance 8 10 t27154)
theorem t11169_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,6,5,2] [] [] t11169 = true := by
  dsimp only [t11169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27154_ok]
  decide +kernel
def t11168 : CertTree := (.advance 8 10 t27153)
theorem t11168_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,6,0,5,2] [] [] t11168 = true := by
  dsimp only [t11168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27153_ok]
  decide +kernel
def t11167 : CertTree := (.advance 8 10 t27152)
theorem t11167_ok : checkTreeNode 11 72 7 [1,0,3,0,4,6,0,0,5,2] [] [] t11167 = true := by
  dsimp only [t11167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27152_ok]
  decide +kernel
def t11166 : CertTree := (.advance 8 10 t27151)
theorem t11166_ok : checkTreeNode 11 72 7 [1,0,3,6,4,0,0,0,5,2] [] [] t11166 = true := by
  dsimp only [t11166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27151_ok]
  decide +kernel
def t11165 : CertTree := (.conflictDup 0 2 8 10)
theorem t11165_ok : checkTreeNode 11 72 7 [1,6,3,0,4,0,0,0,5,2] [] [] t11165 = true := by
  decide +kernel
def t11164 : CertTree := (.dual 10000 [(606,p 0xaaa88e628d1483122082),(303,p 0xaaa88e628b14830e1882),(1061,p 0xa9e78e628b14830e1882),(151,p 0x2a79e318a14840e1882),(152,p 0xf18c60a1082)] [])
theorem t11164_ok : checkTreeNode 11 72 7 [1,0,3,0,4,0,0,0,5,2] [6] [] t11164 = true := by
  decide +kernel
def t3556 : CertTree := (.branch false t11177 [(1,t11178),(3,t11179),(6,t11180),(7,t11181),(8,t11182)])
theorem t3556_ok : checkTreeNode 11 72 6 [1,0,3,0,5,4,0,0,0,2] [] [] t3556 = true := by
  dsimp only [t3556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11177_ok,t11178_ok,t11179_ok,t11180_ok,t11181_ok,t11182_ok]
  decide +kernel
def t3555 : CertTree := (.branch false t11171 [(1,t11172),(4,t11173),(6,t11174),(7,t11175),(8,t11176)])
theorem t3555_ok : checkTreeNode 11 72 6 [1,0,3,5,0,4,0,0,0,2] [] [] t3555 = true := by
  dsimp only [t3555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11171_ok,t11172_ok,t11173_ok,t11174_ok,t11175_ok,t11176_ok]
  decide +kernel
def t3554 : CertTree := (.advance 0 2 t11170)
theorem t3554_ok : checkTreeNode 11 72 6 [1,5,3,0,0,4,0,0,0,2] [] [] t3554 = true := by
  dsimp only [t3554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11170_ok]
  decide +kernel
def t3553 : CertTree := (.dual 10002 [(366,p 0x2aaaa51cc44f1883162882),(610,p 0x2aaaa41cc3cd1483122082),(244,p 0x2aa9e39cc34b10830e1882),(365,p 0xaaa78e730d14840e1882),(244,p 0xaa278e730d10840e1882)] [])
theorem t3553_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,0,0,2] [5] [] t3553 = true := by
  decide +kernel
def t3552 : CertTree := (.branch false t11164 [(1,t11165),(3,t11166),(5,t11167),(6,t11168),(7,t11169)])
theorem t3552_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,0,5,2] [] [] t3552 = true := by
  dsimp only [t3552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11164_ok,t11165_ok,t11166_ok,t11167_ok,t11168_ok,t11169_ok]
  decide +kernel
end Pure11L72
