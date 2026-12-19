import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210885 : CertTree := (.conflictDup 5 8 8 10)
theorem t210885_ok : checkTreeNode 12 85 17 [3,10,1,0,9,8,7,5,16,4,2] [] [] t210885 = true := by
  decide +kernel
def t210884 : CertTree := (.conflictDup 2 4 4 6)
theorem t210884_ok : checkTreeNode 12 85 17 [3,10,1,16,9,8,7,5,0,4,2] [] [] t210884 = true := by
  decide +kernel
def t210883 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210883_ok : checkTreeNode 12 85 17 [3,10,1,0,9,8,7,5,0,4,2] [16] [] t210883 = true := by
  decide +kernel
def t210144 : CertTree := (.branch false t210883 [(3,t210884),(8,t210885)])
theorem t210144_ok : checkTreeNode 12 85 16 [3,10,1,0,9,8,7,5,0,4,2] [] [] t210144 = true := by
  dsimp only [t210144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210883_ok,t210884_ok,t210885_ok]
  decide +kernel
def t210143 : CertTree := (.conflictDup 5 8 8 11)
theorem t210143_ok : checkTreeNode 12 85 16 [3,10,1,0,8,9,7,5,15,4,2] [] [] t210143 = true := by
  decide +kernel
def t210142 : CertTree := (.conflictDup 2 4 5 7)
theorem t210142_ok : checkTreeNode 12 85 16 [3,10,1,15,8,9,7,5,0,4,2] [] [] t210142 = true := by
  decide +kernel
def t210141 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210141_ok : checkTreeNode 12 85 16 [3,10,1,0,8,9,7,5,0,4,2] [15] [] t210141 = true := by
  decide +kernel
def t207746 : CertTree := (.advance 5 7 t210144)
theorem t207746_ok : checkTreeNode 12 85 15 [3,10,1,0,9,8,7,5,0,4,2] [] [] t207746 = true := by
  dsimp only [t207746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210144_ok]
  decide +kernel
def t207745 : CertTree := (.branch false t210141 [(3,t210142),(8,t210143)])
theorem t207745_ok : checkTreeNode 12 85 15 [3,10,1,0,8,9,7,5,0,4,2] [] [] t207745 = true := by
  dsimp only [t207745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210141_ok,t210142_ok,t210143_ok]
  decide +kernel
def t207744 : CertTree := (.conflictDup 5 7 8 10)
theorem t207744_ok : checkTreeNode 12 85 15 [3,9,1,0,8,7,11,5,14,4,2] [] [] t207744 = true := by
  decide +kernel
def t207743 : CertTree := (.conflictDup 2 5 5 8)
theorem t207743_ok : checkTreeNode 12 85 15 [3,9,1,14,8,7,11,5,0,4,2] [] [] t207743 = true := by
  decide +kernel
def t207742 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207742_ok : checkTreeNode 12 85 15 [3,9,1,0,8,7,11,5,0,4,2] [14] [] t207742 = true := by
  decide +kernel
def t207741 : CertTree := (.conflictDup 5 7 8 11)
theorem t207741_ok : checkTreeNode 12 85 15 [3,8,1,0,10,7,13,5,14,4,2] [] [] t207741 = true := by
  decide +kernel
def t207740 : CertTree := (.conflictDup 2 5 5 8)
theorem t207740_ok : checkTreeNode 12 85 15 [3,8,1,14,10,7,13,5,0,4,2] [] [] t207740 = true := by
  decide +kernel
def t207739 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207739_ok : checkTreeNode 12 85 15 [3,8,1,0,10,7,13,5,0,4,2] [14] [] t207739 = true := by
  decide +kernel
def t207738 : CertTree := (.conflictDup 5 7 7 9)
theorem t207738_ok : checkTreeNode 12 85 15 [3,9,1,0,7,8,11,5,14,4,2] [] [] t207738 = true := by
  decide +kernel
def t207737 : CertTree := (.conflictDup 1 4 5 8)
theorem t207737_ok : checkTreeNode 12 85 15 [3,9,1,14,7,8,11,5,0,4,2] [] [] t207737 = true := by
  decide +kernel
def t207736 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207736_ok : checkTreeNode 12 85 15 [3,9,1,0,7,8,11,5,0,4,2] [14] [] t207736 = true := by
  decide +kernel
def t207735 : CertTree := (.conflictDup 6 8 8 10)
theorem t207735_ok : checkTreeNode 12 85 15 [3,8,1,0,7,10,13,5,14,4,2] [] [] t207735 = true := by
  decide +kernel
def t207734 : CertTree := (.conflictDup 1 4 5 7)
theorem t207734_ok : checkTreeNode 12 85 15 [3,8,1,14,7,10,13,5,0,4,2] [] [] t207734 = true := by
  decide +kernel
def t207733 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207733_ok : checkTreeNode 12 85 15 [3,8,1,0,7,10,13,5,0,4,2] [14] [] t207733 = true := by
  decide +kernel
def t200939 : CertTree := (.advance 0 3 t207746)
theorem t200939_ok : checkTreeNode 12 85 14 [3,10,1,0,9,8,7,5,0,4,2] [] [] t200939 = true := by
  dsimp only [t200939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207746_ok]
  decide +kernel
def t200938 : CertTree := (.advance 0 3 t207745)
theorem t200938_ok : checkTreeNode 12 85 14 [3,10,1,0,8,9,7,5,0,4,2] [] [] t200938 = true := by
  dsimp only [t200938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207745_ok]
  decide +kernel
def t200937 : CertTree := (.branch false t207742 [(3,t207743),(8,t207744)])
theorem t200937_ok : checkTreeNode 12 85 14 [3,9,1,0,8,7,11,5,0,4,2] [] [] t200937 = true := by
  dsimp only [t200937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207742_ok,t207743_ok,t207744_ok]
  decide +kernel
def t200936 : CertTree := (.conflictDup 4 6 8 10)
theorem t200936_ok : checkTreeNode 12 85 14 [3,8,1,0,10,7,0,5,13,4,2] [] [] t200936 = true := by
  decide +kernel
def t200935 : CertTree := (.branch false t207739 [(3,t207740),(8,t207741)])
theorem t200935_ok : checkTreeNode 12 85 14 [3,8,1,0,10,7,13,5,0,4,2] [] [] t200935 = true := by
  dsimp only [t200935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207739_ok,t207740_ok,t207741_ok]
  decide +kernel
def t200934 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t200934_ok : checkTreeNode 12 85 14 [3,8,1,13,10,7,0,5,0,4,2] [] [] t200934 = true := by
  decide +kernel
def t200933 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200933_ok : checkTreeNode 12 85 14 [3,8,1,0,10,7,0,5,0,4,2] [13] [] t200933 = true := by
  decide +kernel
def t200932 : CertTree := (.branch false t207736 [(3,t207737),(8,t207738)])
theorem t200932_ok : checkTreeNode 12 85 14 [3,9,1,0,7,8,11,5,0,4,2] [] [] t200932 = true := by
  dsimp only [t200932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207736_ok,t207737_ok,t207738_ok]
  decide +kernel
def t200931 : CertTree := (.conflictDup 4 6 8 10)
theorem t200931_ok : checkTreeNode 12 85 14 [3,8,1,0,7,10,0,5,13,4,2] [] [] t200931 = true := by
  decide +kernel
def t200930 : CertTree := (.branch false t207733 [(3,t207734),(8,t207735)])
theorem t200930_ok : checkTreeNode 12 85 14 [3,8,1,0,7,10,13,5,0,4,2] [] [] t200930 = true := by
  dsimp only [t200930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207733_ok,t207734_ok,t207735_ok]
  decide +kernel
def t200929 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200929_ok : checkTreeNode 12 85 14 [3,8,1,13,7,10,0,5,0,4,2] [] [] t200929 = true := by
  decide +kernel
def t200928 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200928_ok : checkTreeNode 12 85 14 [3,8,1,0,7,10,0,5,0,4,2] [13] [] t200928 = true := by
  decide +kernel
def t184996 : CertTree := (.advance 0 2 t200939)
theorem t184996_ok : checkTreeNode 12 85 13 [3,10,1,0,9,8,7,5,0,4,2] [] [] t184996 = true := by
  dsimp only [t184996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200939_ok]
  decide +kernel
def t184995 : CertTree := (.advance 0 2 t200938)
theorem t184995_ok : checkTreeNode 12 85 13 [3,10,1,0,8,9,7,5,0,4,2] [] [] t184995 = true := by
  dsimp only [t184995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200938_ok]
  decide +kernel
def t184994 : CertTree := (.advance 0 3 t200937)
theorem t184994_ok : checkTreeNode 12 85 13 [3,9,1,0,8,7,11,5,0,4,2] [] [] t184994 = true := by
  dsimp only [t184994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200937_ok]
  decide +kernel
def t184993 : CertTree := (.branch false t200933 [(3,t200934),(6,t200935),(8,t200936)])
theorem t184993_ok : checkTreeNode 12 85 13 [3,8,1,0,10,7,0,5,0,4,2] [] [] t184993 = true := by
  dsimp only [t184993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200933_ok,t200934_ok,t200935_ok,t200936_ok]
  decide +kernel
def t184992 : CertTree := (.advance 0 3 t200932)
theorem t184992_ok : checkTreeNode 12 85 13 [3,9,1,0,7,8,11,5,0,4,2] [] [] t184992 = true := by
  dsimp only [t184992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200932_ok]
  decide +kernel
def t184991 : CertTree := (.branch false t200928 [(3,t200929),(6,t200930),(8,t200931)])
theorem t184991_ok : checkTreeNode 12 85 13 [3,8,1,0,7,10,0,5,0,4,2] [] [] t184991 = true := by
  dsimp only [t184991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200928_ok,t200929_ok,t200930_ok,t200931_ok]
  decide +kernel
def t155850 : CertTree := (.advance 6 8 t184996)
theorem t155850_ok : checkTreeNode 12 85 12 [3,10,1,0,9,8,7,5,0,4,2] [] [] t155850 = true := by
  dsimp only [t155850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184996_ok]
  decide +kernel
def t155849 : CertTree := (.advance 6 8 t184995)
theorem t155849_ok : checkTreeNode 12 85 12 [3,10,1,0,8,9,7,5,0,4,2] [] [] t155849 = true := by
  dsimp only [t155849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184995_ok]
  decide +kernel
def t155848 : CertTree := (.conflictDup 4 6 8 10)
theorem t155848_ok : checkTreeNode 12 85 12 [3,9,1,0,8,7,0,5,11,4,2] [] [] t155848 = true := by
  decide +kernel
def t155847 : CertTree := (.advance 0 2 t184994)
theorem t155847_ok : checkTreeNode 12 85 12 [3,9,1,0,8,7,11,5,0,4,2] [] [] t155847 = true := by
  dsimp only [t155847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184994_ok]
  decide +kernel
def t155846 : CertTree := (.conflictDup 0 2 2 4)
theorem t155846_ok : checkTreeNode 12 85 12 [3,9,1,11,8,7,0,5,0,4,2] [] [] t155846 = true := by
  decide +kernel
def t155845 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155845_ok : checkTreeNode 12 85 12 [3,9,1,0,8,7,0,5,0,4,2] [11] [] t155845 = true := by
  decide +kernel
def t155844 : CertTree := (.advance 0 3 t184993)
theorem t155844_ok : checkTreeNode 12 85 12 [3,8,1,0,10,7,0,5,0,4,2] [] [] t155844 = true := by
  dsimp only [t155844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184993_ok]
  decide +kernel
def t155843 : CertTree := (.conflictDup 4 6 8 10)
theorem t155843_ok : checkTreeNode 12 85 12 [3,9,1,0,7,8,0,5,11,4,2] [] [] t155843 = true := by
  decide +kernel
def t155842 : CertTree := (.advance 0 2 t184992)
theorem t155842_ok : checkTreeNode 12 85 12 [3,9,1,0,7,8,11,5,0,4,2] [] [] t155842 = true := by
  dsimp only [t155842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184992_ok]
  decide +kernel
def t155841 : CertTree := (.conflictDup 0 2 2 4)
theorem t155841_ok : checkTreeNode 12 85 12 [3,9,1,11,7,8,0,5,0,4,2] [] [] t155841 = true := by
  decide +kernel
def t155840 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155840_ok : checkTreeNode 12 85 12 [3,9,1,0,7,8,0,5,0,4,2] [11] [] t155840 = true := by
  decide +kernel
def t155839 : CertTree := (.advance 0 3 t184991)
theorem t155839_ok : checkTreeNode 12 85 12 [3,8,1,0,7,10,0,5,0,4,2] [] [] t155839 = true := by
  dsimp only [t155839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184991_ok]
  decide +kernel
def t115915 : CertTree := (.conflictDup 5 7 7 9)
theorem t115915_ok : checkTreeNode 12 85 11 [3,0,1,0,9,8,7,5,10,4,2] [] [] t115915 = true := by
  decide +kernel
def t115914 : CertTree := (.conflictDup 2 5 5 8)
theorem t115914_ok : checkTreeNode 12 85 11 [3,0,1,10,9,8,7,5,0,4,2] [] [] t115914 = true := by
  decide +kernel
def t115913 : CertTree := (.advance 1 3 t155850)
theorem t115913_ok : checkTreeNode 12 85 11 [3,10,1,0,9,8,7,5,0,4,2] [] [] t115913 = true := by
  dsimp only [t115913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155850_ok]
  decide +kernel
def t115912 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115912_ok : checkTreeNode 12 85 11 [3,0,1,0,9,8,7,5,0,4,2] [10] [] t115912 = true := by
  decide +kernel
def t115911 : CertTree := (.conflictDup 5 7 8 11)
theorem t115911_ok : checkTreeNode 12 85 11 [3,0,1,0,8,9,7,5,10,4,2] [] [] t115911 = true := by
  decide +kernel
def t115910 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115910_ok : checkTreeNode 12 85 11 [3,0,1,10,8,9,7,5,0,4,2] [] [] t115910 = true := by
  decide +kernel
def t115909 : CertTree := (.advance 1 3 t155849)
theorem t115909_ok : checkTreeNode 12 85 11 [3,10,1,0,8,9,7,5,0,4,2] [] [] t115909 = true := by
  dsimp only [t115909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155849_ok]
  decide +kernel
def t115908 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115908_ok : checkTreeNode 12 85 11 [3,0,1,0,8,9,7,5,0,4,2] [10] [] t115908 = true := by
  decide +kernel
def t115907 : CertTree := (.conflictDup 4 6 8 11)
theorem t115907_ok : checkTreeNode 12 85 11 [3,0,1,0,9,7,8,5,10,4,2] [] [] t115907 = true := by
  decide +kernel
def t115906 : CertTree := (.conflictDup 2 5 5 8)
theorem t115906_ok : checkTreeNode 12 85 11 [3,0,1,10,9,7,8,5,0,4,2] [] [] t115906 = true := by
  decide +kernel
def t115905 : CertTree := (.conflictDup 0 2 6 8)
theorem t115905_ok : checkTreeNode 12 85 11 [3,10,1,0,9,7,8,5,0,4,2] [] [] t115905 = true := by
  decide +kernel
def t115904 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115904_ok : checkTreeNode 12 85 11 [3,0,1,0,9,7,8,5,0,4,2] [10] [] t115904 = true := by
  decide +kernel
def t115903 : CertTree := (.conflictDup 5 7 8 11)
theorem t115903_ok : checkTreeNode 12 85 11 [3,0,1,0,8,7,9,5,10,4,2] [] [] t115903 = true := by
  decide +kernel
def t115902 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115902_ok : checkTreeNode 12 85 11 [3,0,1,10,8,7,9,5,0,4,2] [] [] t115902 = true := by
  decide +kernel
def t115901 : CertTree := (.conflictDup 0 3 6 8)
theorem t115901_ok : checkTreeNode 12 85 11 [3,10,1,0,8,7,9,5,0,4,2] [] [] t115901 = true := by
  decide +kernel
def t115900 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115900_ok : checkTreeNode 12 85 11 [3,0,1,0,8,7,9,5,0,4,2] [10] [] t115900 = true := by
  decide +kernel
def t115899 : CertTree := (.branch false t155845 [(3,t155846),(6,t155847),(8,t155848)])
theorem t115899_ok : checkTreeNode 12 85 11 [3,9,1,0,8,7,0,5,0,4,2] [] [] t115899 = true := by
  dsimp only [t115899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155845_ok,t155846_ok,t155847_ok,t155848_ok]
  decide +kernel
def t115898 : CertTree := (.dual 10 [(1,p 0x1120e61a58a41842082102),(2,p 0x4473986922106),(2,p 0x294a)] [])
theorem t115898_ok : checkTreeNode 12 85 11 [3,8,1,0,0,7,0,5,10,4,2] [] [] t115898 = true := by
  decide +kernel
def t115897 : CertTree := (.dual 10001 [(1667,p 0x5c94a06922106),(3333,p 0x94a46922106)] [])
theorem t115897_ok : checkTreeNode 12 85 11 [3,8,1,0,0,7,10,5,0,4,2] [] [] t115897 = true := by
  decide +kernel
def t115896 : CertTree := (.advance 0 2 t155844)
theorem t115896_ok : checkTreeNode 12 85 11 [3,8,1,0,10,7,0,5,0,4,2] [] [] t115896 = true := by
  dsimp only [t115896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155844_ok]
  decide +kernel
def t115895 : CertTree := (.conflictDup 0 2 2 4)
theorem t115895_ok : checkTreeNode 12 85 11 [3,8,1,10,0,7,0,5,0,4,2] [] [] t115895 = true := by
  decide +kernel
def t115894 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t115894_ok : checkTreeNode 12 85 11 [3,8,1,0,0,7,0,5,0,4,2] [10] [] t115894 = true := by
  decide +kernel
def t115893 : CertTree := (.conflictDup 4 6 8 11)
theorem t115893_ok : checkTreeNode 12 85 11 [3,0,1,0,7,9,8,5,10,4,2] [] [] t115893 = true := by
  decide +kernel
def t115892 : CertTree := (.conflictDup 3 5 5 7)
theorem t115892_ok : checkTreeNode 12 85 11 [3,0,1,10,7,9,8,5,0,4,2] [] [] t115892 = true := by
  decide +kernel
def t115891 : CertTree := (.conflictDup 0 2 6 8)
theorem t115891_ok : checkTreeNode 12 85 11 [3,10,1,0,7,9,8,5,0,4,2] [] [] t115891 = true := by
  decide +kernel
def t115890 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115890_ok : checkTreeNode 12 85 11 [3,0,1,0,7,9,8,5,0,4,2] [10] [] t115890 = true := by
  decide +kernel
def t115889 : CertTree := (.conflictDup 6 8 8 10)
theorem t115889_ok : checkTreeNode 12 85 11 [3,0,1,0,7,8,9,5,10,4,2] [] [] t115889 = true := by
  decide +kernel
def t115888 : CertTree := (.conflictDup 3 5 5 7)
theorem t115888_ok : checkTreeNode 12 85 11 [3,0,1,10,7,8,9,5,0,4,2] [] [] t115888 = true := by
  decide +kernel
def t115887 : CertTree := (.conflictDup 0 3 6 8)
theorem t115887_ok : checkTreeNode 12 85 11 [3,10,1,0,7,8,9,5,0,4,2] [] [] t115887 = true := by
  decide +kernel
def t115886 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115886_ok : checkTreeNode 12 85 11 [3,0,1,0,7,8,9,5,0,4,2] [10] [] t115886 = true := by
  decide +kernel
def t115885 : CertTree := (.branch false t155840 [(3,t155841),(6,t155842),(8,t155843)])
theorem t115885_ok : checkTreeNode 12 85 11 [3,9,1,0,7,8,0,5,0,4,2] [] [] t115885 = true := by
  dsimp only [t115885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155840_ok,t155841_ok,t155842_ok,t155843_ok]
  decide +kernel
def t115884 : CertTree := (.dual 10000 [(64,p 0x1344731468c41852082902),(1082,p 0x1344731468a41842082102),(128,p 0x1144731458841842082102),(382,p 0x113c63142908),(382,p 0xf3463142108),(64,p 0x79a318a),(382,p 0x1e318c)] [])
theorem t115884_ok : checkTreeNode 12 85 11 [3,8,1,0,7,0,0,5,10,4,2] [] [] t115884 = true := by
  decide +kernel
def t115883 : CertTree := (.dual 10003 [(1429,p 0x5cb4a04a4e44731458a41852082102),(2857,p 0x318c)] [])
theorem t115883_ok : checkTreeNode 12 85 11 [3,8,1,0,7,0,10,5,0,4,2] [] [] t115883 = true := by
  decide +kernel
def t115882 : CertTree := (.advance 0 2 t155839)
theorem t115882_ok : checkTreeNode 12 85 11 [3,8,1,0,7,10,0,5,0,4,2] [] [] t115882 = true := by
  dsimp only [t115882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155839_ok]
  decide +kernel
def t115881 : CertTree := (.conflictDup 0 2 2 4)
theorem t115881_ok : checkTreeNode 12 85 11 [3,8,1,10,7,0,0,5,0,4,2] [] [] t115881 = true := by
  decide +kernel
def t115880 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t115880_ok : checkTreeNode 12 85 11 [3,8,1,0,7,0,0,5,0,4,2] [10] [] t115880 = true := by
  decide +kernel
def t76757 : CertTree := (.conflictDup 5 7 8 11)
theorem t76757_ok : checkTreeNode 12 85 10 [3,0,1,0,0,8,7,5,9,4,2] [] [] t76757 = true := by
  decide +kernel
def t76756 : CertTree := (.branch false t115912 [(1,t115913),(3,t115914),(8,t115915)])
theorem t76756_ok : checkTreeNode 12 85 10 [3,0,1,0,9,8,7,5,0,4,2] [] [] t76756 = true := by
  dsimp only [t76756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115912_ok,t115913_ok,t115914_ok,t115915_ok]
  decide +kernel
def t76755 : CertTree := (.dual 40 [(3,p 0x5cb4a05a4e2d262239481ca3162882),(4,p 0x4a5214a50e1882)] [])
theorem t76755_ok : checkTreeNode 12 85 10 [3,0,1,9,0,8,7,5,0,4,2] [] [] t76755 = true := by
  decide +kernel
def t76754 : CertTree := (.conflictDup 0 2 6 8)
theorem t76754_ok : checkTreeNode 12 85 10 [3,9,1,0,0,8,7,5,0,4,2] [] [] t76754 = true := by
  decide +kernel
def t76753 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76753_ok : checkTreeNode 12 85 10 [3,0,1,0,0,8,7,5,0,4,2] [9] [] t76753 = true := by
  decide +kernel
def t76752 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76752_ok : checkTreeNode 12 85 10 [3,0,1,0,8,0,7,5,9,4,2] [] [] t76752 = true := by
  decide +kernel
def t76751 : CertTree := (.branch false t115908 [(1,t115909),(3,t115910),(8,t115911)])
theorem t76751_ok : checkTreeNode 12 85 10 [3,0,1,0,8,9,7,5,0,4,2] [] [] t76751 = true := by
  dsimp only [t76751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115908_ok,t115909_ok,t115910_ok,t115911_ok]
  decide +kernel
def t76750 : CertTree := (.dual 9998 [(333,p 0x5cb4a05a4e4c8314398818c3162882),(667,p 0x2e5a50252722398a18c4122082),(333,p 0x172d2822398a18c4122082),(667,p 0x18c60a1082)] [])
theorem t76750_ok : checkTreeNode 12 85 10 [3,0,1,9,8,0,7,5,0,4,2] [] [] t76750 = true := by
  decide +kernel
def t76749 : CertTree := (.conflictDup 0 2 6 8)
theorem t76749_ok : checkTreeNode 12 85 10 [3,9,1,0,8,0,7,5,0,4,2] [] [] t76749 = true := by
  decide +kernel
def t76748 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76748_ok : checkTreeNode 12 85 10 [3,0,1,0,8,0,7,5,0,4,2] [9] [] t76748 = true := by
  decide +kernel
def t76747 : CertTree := (.conflictDup 5 7 8 11)
theorem t76747_ok : checkTreeNode 12 85 10 [3,0,1,0,0,7,8,5,9,4,2] [] [] t76747 = true := by
  decide +kernel
def t76746 : CertTree := (.branch false t115904 [(1,t115905),(3,t115906),(8,t115907)])
theorem t76746_ok : checkTreeNode 12 85 10 [3,0,1,0,9,7,8,5,0,4,2] [] [] t76746 = true := by
  dsimp only [t76746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115904_ok,t115905_ok,t115906_ok,t115907_ok]
  decide +kernel
def t76745 : CertTree := (.dual 5001 [(682,p 0x2e5a5025271e314818a3122082),(227,p 0x4a5214a50e1882)] [])
theorem t76745_ok : checkTreeNode 12 85 10 [3,0,1,9,0,7,8,5,0,4,2] [] [] t76745 = true := by
  decide +kernel
def t76744 : CertTree := (.conflictDup 0 3 6 8)
theorem t76744_ok : checkTreeNode 12 85 10 [3,9,1,0,0,7,8,5,0,4,2] [] [] t76744 = true := by
  decide +kernel
def t76743 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76743_ok : checkTreeNode 12 85 10 [3,0,1,0,0,7,8,5,0,4,2] [9] [] t76743 = true := by
  decide +kernel
def t76742 : CertTree := (.conflictDup 4 6 8 11)
theorem t76742_ok : checkTreeNode 12 85 10 [3,0,1,0,8,7,0,5,9,4,2] [] [] t76742 = true := by
  decide +kernel
def t76741 : CertTree := (.branch false t115900 [(1,t115901),(3,t115902),(8,t115903)])
theorem t76741_ok : checkTreeNode 12 85 10 [3,0,1,0,8,7,9,5,0,4,2] [] [] t76741 = true := by
  dsimp only [t76741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115900_ok,t115901_ok,t115902_ok,t115903_ok]
  decide +kernel
def t76740 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76740_ok : checkTreeNode 12 85 10 [3,0,1,9,8,7,0,5,0,4,2] [] [] t76740 = true := by
  decide +kernel
def t76739 : CertTree := (.advance 1 3 t115899)
theorem t76739_ok : checkTreeNode 12 85 10 [3,9,1,0,8,7,0,5,0,4,2] [] [] t76739 = true := by
  dsimp only [t76739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115899_ok]
  decide +kernel
def t76738 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76738_ok : checkTreeNode 12 85 10 [3,0,1,0,8,7,0,5,0,4,2] [9] [] t76738 = true := by
  decide +kernel
def t76737 : CertTree := (.branch false t115894 [(3,t115895),(4,t115896),(6,t115897),(8,t115898)])
theorem t76737_ok : checkTreeNode 12 85 10 [3,8,1,0,0,7,0,5,0,4,2] [] [] t76737 = true := by
  dsimp only [t76737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115894_ok,t115895_ok,t115896_ok,t115897_ok,t115898_ok]
  decide +kernel
def t76736 : CertTree := (.conflictDup 6 8 8 10)
theorem t76736_ok : checkTreeNode 12 85 10 [3,0,1,0,7,0,8,5,9,4,2] [] [] t76736 = true := by
  decide +kernel
def t76735 : CertTree := (.branch false t115890 [(1,t115891),(3,t115892),(8,t115893)])
theorem t76735_ok : checkTreeNode 12 85 10 [3,0,1,0,7,9,8,5,0,4,2] [] [] t76735 = true := by
  dsimp only [t76735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115890_ok,t115891_ok,t115892_ok,t115893_ok]
  decide +kernel
def t76734 : CertTree := (.dual 10000 [(117,p 0x5cb4a05a4e4c831439881cc3162882),(430,p 0x5cb4a05a4e4c8314398818c3162882),(117,p 0x5cb4a05a4e448314398818c3162882),(78,p 0x172d281693911cc5122082),(860,p 0x16948f18c50e1882),(195,p 0x4a521cc60e1882)] [])
theorem t76734_ok : checkTreeNode 12 85 10 [3,0,1,9,7,0,8,5,0,4,2] [] [] t76734 = true := by
  decide +kernel
def t76733 : CertTree := (.conflictDup 0 3 6 8)
theorem t76733_ok : checkTreeNode 12 85 10 [3,9,1,0,7,0,8,5,0,4,2] [] [] t76733 = true := by
  decide +kernel
def t76732 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76732_ok : checkTreeNode 12 85 10 [3,0,1,0,7,0,8,5,0,4,2] [9] [] t76732 = true := by
  decide +kernel
def t76731 : CertTree := (.conflictDup 4 6 8 11)
theorem t76731_ok : checkTreeNode 12 85 10 [3,0,1,0,7,8,0,5,9,4,2] [] [] t76731 = true := by
  decide +kernel
def t76730 : CertTree := (.branch false t115886 [(1,t115887),(3,t115888),(8,t115889)])
theorem t76730_ok : checkTreeNode 12 85 10 [3,0,1,0,7,8,9,5,0,4,2] [] [] t76730 = true := by
  dsimp only [t76730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115886_ok,t115887_ok,t115888_ok,t115889_ok]
  decide +kernel
def t76729 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76729_ok : checkTreeNode 12 85 10 [3,0,1,9,7,8,0,5,0,4,2] [] [] t76729 = true := by
  decide +kernel
def t76728 : CertTree := (.advance 1 3 t115885)
theorem t76728_ok : checkTreeNode 12 85 10 [3,9,1,0,7,8,0,5,0,4,2] [] [] t76728 = true := by
  dsimp only [t76728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115885_ok]
  decide +kernel
def t76727 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76727_ok : checkTreeNode 12 85 10 [3,0,1,0,7,8,0,5,0,4,2] [9] [] t76727 = true := by
  decide +kernel
def t76726 : CertTree := (.branch false t115880 [(3,t115881),(5,t115882),(6,t115883),(8,t115884)])
theorem t76726_ok : checkTreeNode 12 85 10 [3,8,1,0,7,0,0,5,0,4,2] [] [] t76726 = true := by
  dsimp only [t76726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115880_ok,t115881_ok,t115882_ok,t115883_ok,t115884_ok]
  decide +kernel
def t41502 : CertTree := (.conflictDup 6 8 8 10)
theorem t41502_ok : checkTreeNode 12 85 9 [3,0,1,0,0,0,7,5,8,4,2] [] [] t41502 = true := by
  decide +kernel
def t41501 : CertTree := (.branch false t76753 [(1,t76754),(3,t76755),(4,t76756),(8,t76757)])
theorem t41501_ok : checkTreeNode 12 85 9 [3,0,1,0,0,8,7,5,0,4,2] [] [] t41501 = true := by
  dsimp only [t41501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76753_ok,t76754_ok,t76755_ok,t76756_ok,t76757_ok]
  decide +kernel
def t41500 : CertTree := (.branch false t76748 [(1,t76749),(3,t76750),(5,t76751),(8,t76752)])
theorem t41500_ok : checkTreeNode 12 85 9 [3,0,1,0,8,0,7,5,0,4,2] [] [] t41500 = true := by
  dsimp only [t41500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76748_ok,t76749_ok,t76750_ok,t76751_ok,t76752_ok]
  decide +kernel
def t41499 : CertTree := (.dual 50 [(2,p 0xb96940b49c9a239481ca3162882),(5,p 0xb94940949c89e294814a3122082),(1,p 0xf14a50e1882)] [])
theorem t41499_ok : checkTreeNode 12 85 9 [3,0,1,8,0,0,7,5,0,4,2] [] [] t41499 = true := by
  decide +kernel
def t41498 : CertTree := (.conflictDup 0 3 6 8)
theorem t41498_ok : checkTreeNode 12 85 9 [3,8,1,0,0,0,7,5,0,4,2] [] [] t41498 = true := by
  decide +kernel
def t41497 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41497_ok : checkTreeNode 12 85 9 [3,0,1,0,0,0,7,5,0,4,2] [8] [] t41497 = true := by
  decide +kernel
def t41496 : CertTree := (.dual 10002 [(311,p 0x2e49cc44f1883162882),(75,p 0x2a41cc3cd1483122082),(634,p 0x2641cc3cd1483122082),(112,p 0x2639cc3cb1483122082),(74,p 0x2639cc3cb14830e1882),(249,p 0x1e39cc3c910830e1882),(75,p 0x1e39cc34910830e1882),(174,p 0x1e39cc18a50e1882),(75,p 0x39ce18a50e1882)] [])
theorem t41496_ok : checkTreeNode 12 85 9 [3,0,1,0,0,7,0,5,8,4,2] [] [] t41496 = true := by
  decide +kernel
def t41495 : CertTree := (.branch false t76743 [(1,t76744),(3,t76745),(4,t76746),(8,t76747)])
theorem t41495_ok : checkTreeNode 12 85 9 [3,0,1,0,0,7,8,5,0,4,2] [] [] t41495 = true := by
  dsimp only [t41495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76743_ok,t76744_ok,t76745_ok,t76746_ok,t76747_ok]
  decide +kernel
def t41494 : CertTree := (.branch false t76738 [(1,t76739),(3,t76740),(6,t76741),(8,t76742)])
theorem t41494_ok : checkTreeNode 12 85 9 [3,0,1,0,8,7,0,5,0,4,2] [] [] t41494 = true := by
  dsimp only [t41494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76738_ok,t76739_ok,t76740_ok,t76741_ok,t76742_ok]
  decide +kernel
def t41493 : CertTree := (.dual 10003 [(70,p 0xb9694172ce622414820a31e3082),(210,p 0xb96941320e61e314818a3122082),(979,p 0xb96941320e61e314814a3122082),(210,p 0xb92941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t41493_ok : checkTreeNode 12 85 9 [3,0,1,8,0,7,0,5,0,4,2] [] [] t41493 = true := by
  decide +kernel
def t41492 : CertTree := (.advance 1 3 t76737)
theorem t41492_ok : checkTreeNode 12 85 9 [3,8,1,0,0,7,0,5,0,4,2] [] [] t41492 = true := by
  dsimp only [t41492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76737_ok]
  decide +kernel
def t41491 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41491_ok : checkTreeNode 12 85 9 [3,0,1,0,0,7,0,5,0,4,2] [8] [] t41491 = true := by
  decide +kernel
def t41490 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t41490_ok : checkTreeNode 12 85 9 [3,0,1,0,7,0,0,5,8,4,2] [] [] t41490 = true := by
  decide +kernel
def t41489 : CertTree := (.branch false t76732 [(1,t76733),(3,t76734),(5,t76735),(8,t76736)])
theorem t41489_ok : checkTreeNode 12 85 9 [3,0,1,0,7,0,8,5,0,4,2] [] [] t41489 = true := by
  dsimp only [t41489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76732_ok,t76733_ok,t76734_ok,t76735_ok,t76736_ok]
  decide +kernel
def t41488 : CertTree := (.branch false t76727 [(1,t76728),(3,t76729),(6,t76730),(8,t76731)])
theorem t41488_ok : checkTreeNode 12 85 9 [3,0,1,0,7,8,0,5,0,4,2] [] [] t41488 = true := by
  dsimp only [t41488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76727_ok,t76728_ok,t76729_ok,t76730_ok,t76731_ok]
  decide +kernel
def t41487 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41487_ok : checkTreeNode 12 85 9 [3,0,1,8,7,0,0,5,0,4,2] [] [] t41487 = true := by
  decide +kernel
def t41486 : CertTree := (.advance 1 3 t76726)
theorem t41486_ok : checkTreeNode 12 85 9 [3,8,1,0,7,0,0,5,0,4,2] [] [] t41486 = true := by
  dsimp only [t41486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76726_ok]
  decide +kernel
def t41485 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41485_ok : checkTreeNode 12 85 9 [3,0,1,0,7,0,0,5,0,4,2] [8] [] t41485 = true := by
  decide +kernel
def t20505 : CertTree := (.dual 10002 [(311,p 0x5d344f1883162882),(75,p 0x5513cd1483122082),(634,p 0x4d13cd1483122082),(112,p 0x4cf3cb1483122082),(74,p 0x4cf3cb14830e1882),(249,p 0x3cf3c910830e1882),(75,p 0x3cf34910830e1882),(174,p 0x3cf18a50e1882),(75,p 0x3cd18a50e1882)] [])
theorem t20505_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,0,5,7,4,2] [] [] t20505 = true := by
  decide +kernel
def t20504 : CertTree := (.branch false t41497 [(1,t41498),(3,t41499),(4,t41500),(5,t41501),(8,t41502)])
theorem t20504_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,7,5,0,4,2] [] [] t20504 = true := by
  dsimp only [t20504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41497_ok,t41498_ok,t41499_ok,t41500_ok,t41501_ok,t41502_ok]
  decide +kernel
def t20503 : CertTree := (.branch false t41491 [(1,t41492),(3,t41493),(4,t41494),(6,t41495),(8,t41496)])
theorem t20503_ok : checkTreeNode 12 85 8 [3,0,1,0,0,7,0,5,0,4,2] [] [] t20503 = true := by
  dsimp only [t20503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41491_ok,t41492_ok,t41493_ok,t41494_ok,t41495_ok,t41496_ok]
  decide +kernel
def t20502 : CertTree := (.branch false t41485 [(1,t41486),(3,t41487),(5,t41488),(6,t41489),(8,t41490)])
theorem t20502_ok : checkTreeNode 12 85 8 [3,0,1,0,7,0,0,5,0,4,2] [] [] t20502 = true := by
  dsimp only [t20502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41485_ok,t41486_ok,t41487_ok,t41488_ok,t41489_ok,t41490_ok]
  decide +kernel
def t20501 : CertTree := (.dual 10001 [(263,p 0x172d282e9a2394818a3162882),(1053,p 0x172d282689e314814a3122082),(789,p 0x3cd14a50a1082)] [])
theorem t20501_ok : checkTreeNode 12 85 8 [3,0,1,7,0,0,0,5,0,4,2] [] [] t20501 = true := by
  decide +kernel
def t20500 : CertTree := (.dual 10002 [(1429,p 0x172d282289a58a41842082102),(1428,p 0x2529226962108),(1429,p 0x79a294a),(1428,p 0x1a294a)] [])
theorem t20500_ok : checkTreeNode 12 85 8 [3,7,1,0,0,0,0,5,0,4,2] [] [] t20500 = true := by
  decide +kernel
def t20499 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t20499_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,0,5,0,4,2] [7] [] t20499 = true := by
  decide +kernel
def t9490 : CertTree := (.branch false t20499 [(1,t20500),(3,t20501),(4,t20502),(5,t20503),(6,t20504),(8,t20505)])
theorem t9490_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,0,5,0,4,2] [] [] t9490 = true := by
  dsimp only [t9490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20499_ok,t20500_ok,t20501_ok,t20502_ok,t20503_ok,t20504_ok,t20505_ok]
  decide +kernel
def t3803 : CertTree := (.conflictDup 0 2 3 5)
theorem t3803_ok : checkTreeNode 12 85 6 [2,4,0,1,5,0,0,0,0,0,3] [] [] t3803 = true := by
  decide +kernel
def t3802 : CertTree := (.conflictDup 0 2 2 4)
theorem t3802_ok : checkTreeNode 12 85 6 [2,4,5,1,0,0,0,0,0,0,3] [] [] t3802 = true := by
  decide +kernel
def t3801 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t3801_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,0,0,0,0,3] [5] [] t3801 = true := by
  decide +kernel
def t3758 : CertTree := (.dual 10001 [(714,p 0x175513cd1883122082),(476,p 0x174cf3cb14830e1882),(239,p 0x1344f3cb14830e1882),(714,p 0x113cf34910830e1882)] [])
theorem t3758_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,0,5,4,2] [] [] t3758 = true := by
  decide +kernel
def t3757 : CertTree := (.advance 9 11 t9490)
theorem t3757_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,5,0,4,2] [] [] t3757 = true := by
  dsimp only [t3757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9490_ok]
  decide +kernel
end Pure12L85
