import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207732 : CertTree := (.conflictDup 5 7 8 11)
theorem t207732_ok : checkTreeNode 12 85 15 [3,8,1,0,7,14,5,10,13,4,2] [] [] t207732 = true := by
  decide +kernel
def t207731 : CertTree := (.conflictDup 1 4 7 9)
theorem t207731_ok : checkTreeNode 12 85 15 [3,8,1,14,7,0,5,10,13,4,2] [] [] t207731 = true := by
  decide +kernel
def t207730 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207730_ok : checkTreeNode 12 85 15 [3,8,1,0,7,0,5,10,13,4,2] [14] [] t207730 = true := by
  decide +kernel
def t207729 : CertTree := (.conflictDup 4 6 8 11)
theorem t207729_ok : checkTreeNode 12 85 15 [3,8,1,0,7,13,5,10,14,4,2] [] [] t207729 = true := by
  decide +kernel
def t207728 : CertTree := (.conflictDup 2 4 6 8)
theorem t207728_ok : checkTreeNode 12 85 15 [3,8,1,14,7,13,5,10,0,4,2] [] [] t207728 = true := by
  decide +kernel
def t207727 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207727_ok : checkTreeNode 12 85 15 [3,8,1,0,7,13,5,10,0,4,2] [14] [] t207727 = true := by
  decide +kernel
def t207726 : CertTree := (.conflictDup 6 8 8 11)
theorem t207726_ok : checkTreeNode 12 85 15 [3,8,1,0,10,5,13,7,14,4,2] [] [] t207726 = true := by
  decide +kernel
def t207725 : CertTree := (.conflictDup 2 5 5 8)
theorem t207725_ok : checkTreeNode 12 85 15 [3,8,1,14,10,5,13,7,0,4,2] [] [] t207725 = true := by
  decide +kernel
def t207724 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207724_ok : checkTreeNode 12 85 15 [3,8,1,0,10,5,13,7,0,4,2] [14] [] t207724 = true := by
  decide +kernel
def t200927 : CertTree := (.branch false t207730 [(3,t207731),(5,t207732)])
theorem t200927_ok : checkTreeNode 12 85 14 [3,8,1,0,7,0,5,10,13,4,2] [] [] t200927 = true := by
  dsimp only [t200927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207730_ok,t207731_ok,t207732_ok]
  decide +kernel
def t200926 : CertTree := (.branch false t207727 [(3,t207728),(8,t207729)])
theorem t200926_ok : checkTreeNode 12 85 14 [3,8,1,0,7,13,5,10,0,4,2] [] [] t200926 = true := by
  dsimp only [t200926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207727_ok,t207728_ok,t207729_ok]
  decide +kernel
def t200925 : CertTree := (.dual 3 [(1,p 0x2d291e318a)] [])
theorem t200925_ok : checkTreeNode 12 85 14 [3,8,1,13,7,0,5,10,0,4,2] [] [] t200925 = true := by
  decide +kernel
def t200924 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t200924_ok : checkTreeNode 12 85 14 [3,8,1,0,7,0,5,10,0,4,2] [13] [] t200924 = true := by
  decide +kernel
def t200923 : CertTree := (.dual 9999 [(714,p 0x890730739468c41842082102),(2143,p 0x111ce6122106)] [])
theorem t200923_ok : checkTreeNode 12 85 14 [3,8,1,0,10,5,0,7,13,4,2] [] [] t200923 = true := by
  decide +kernel
def t200922 : CertTree := (.branch false t207724 [(3,t207725),(8,t207726)])
theorem t200922_ok : checkTreeNode 12 85 14 [3,8,1,0,10,5,13,7,0,4,2] [] [] t200922 = true := by
  dsimp only [t200922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207724_ok,t207725_ok,t207726_ok]
  decide +kernel
def t200921 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t200921_ok : checkTreeNode 12 85 14 [3,8,1,13,10,5,0,7,0,4,2] [] [] t200921 = true := by
  decide +kernel
def t200920 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200920_ok : checkTreeNode 12 85 14 [3,8,1,0,10,5,0,7,0,4,2] [13] [] t200920 = true := by
  decide +kernel
def t184990 : CertTree := (.branch false t200924 [(3,t200925),(5,t200926),(8,t200927)])
theorem t184990_ok : checkTreeNode 12 85 13 [3,8,1,0,7,0,5,10,0,4,2] [] [] t184990 = true := by
  dsimp only [t184990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200924_ok,t200925_ok,t200926_ok,t200927_ok]
  decide +kernel
def t184989 : CertTree := (.branch false t200920 [(3,t200921),(6,t200922),(8,t200923)])
theorem t184989_ok : checkTreeNode 12 85 13 [3,8,1,0,10,5,0,7,0,4,2] [] [] t184989 = true := by
  dsimp only [t184989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200920_ok,t200921_ok,t200922_ok,t200923_ok]
  decide +kernel
def t155838 : CertTree := (.advance 0 3 t184990)
theorem t155838_ok : checkTreeNode 12 85 12 [3,8,1,0,7,0,5,10,0,4,2] [] [] t155838 = true := by
  dsimp only [t155838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184990_ok]
  decide +kernel
def t155837 : CertTree := (.advance 0 3 t184989)
theorem t155837_ok : checkTreeNode 12 85 12 [3,8,1,0,10,5,0,7,0,4,2] [] [] t155837 = true := by
  dsimp only [t155837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184989_ok]
  decide +kernel
def t115879 : CertTree := (.conflictDup 4 6 7 9)
theorem t115879_ok : checkTreeNode 12 85 11 [3,0,1,0,9,8,5,7,10,4,2] [] [] t115879 = true := by
  decide +kernel
def t115878 : CertTree := (.conflictDup 2 5 5 8)
theorem t115878_ok : checkTreeNode 12 85 11 [3,0,1,10,9,8,5,7,0,4,2] [] [] t115878 = true := by
  decide +kernel
def t115877 : CertTree := (.conflictDup 0 2 5 7)
theorem t115877_ok : checkTreeNode 12 85 11 [3,10,1,0,9,8,5,7,0,4,2] [] [] t115877 = true := by
  decide +kernel
def t115876 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115876_ok : checkTreeNode 12 85 11 [3,0,1,0,9,8,5,7,0,4,2] [10] [] t115876 = true := by
  decide +kernel
def t115875 : CertTree := (.conflictDup 5 7 8 10)
theorem t115875_ok : checkTreeNode 12 85 11 [3,0,1,0,8,9,5,7,10,4,2] [] [] t115875 = true := by
  decide +kernel
def t115874 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115874_ok : checkTreeNode 12 85 11 [3,0,1,10,8,9,5,7,0,4,2] [] [] t115874 = true := by
  decide +kernel
def t115873 : CertTree := (.conflictDup 0 3 5 7)
theorem t115873_ok : checkTreeNode 12 85 11 [3,10,1,0,8,9,5,7,0,4,2] [] [] t115873 = true := by
  decide +kernel
def t115872 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115872_ok : checkTreeNode 12 85 11 [3,0,1,0,8,9,5,7,0,4,2] [10] [] t115872 = true := by
  decide +kernel
def t115871 : CertTree := (.conflictDup 4 6 8 11)
theorem t115871_ok : checkTreeNode 12 85 11 [3,0,1,0,7,9,5,8,10,4,2] [] [] t115871 = true := by
  decide +kernel
def t115870 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115870_ok : checkTreeNode 12 85 11 [3,0,1,10,7,9,5,8,0,4,2] [] [] t115870 = true := by
  decide +kernel
def t115869 : CertTree := (.conflictDup 0 2 6 8)
theorem t115869_ok : checkTreeNode 12 85 11 [3,10,1,0,7,9,5,8,0,4,2] [] [] t115869 = true := by
  decide +kernel
def t115868 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115868_ok : checkTreeNode 12 85 11 [3,0,1,0,7,9,5,8,0,4,2] [10] [] t115868 = true := by
  decide +kernel
def t115867 : CertTree := (.conflictDup 6 8 8 10)
theorem t115867_ok : checkTreeNode 12 85 11 [3,0,1,0,7,8,5,9,10,4,2] [] [] t115867 = true := by
  decide +kernel
def t115866 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115866_ok : checkTreeNode 12 85 11 [3,0,1,10,7,8,5,9,0,4,2] [] [] t115866 = true := by
  decide +kernel
def t115865 : CertTree := (.conflictDup 0 3 6 8)
theorem t115865_ok : checkTreeNode 12 85 11 [3,10,1,0,7,8,5,9,0,4,2] [] [] t115865 = true := by
  decide +kernel
def t115864 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115864_ok : checkTreeNode 12 85 11 [3,0,1,0,7,8,5,9,0,4,2] [10] [] t115864 = true := by
  decide +kernel
def t115863 : CertTree := (.dual 9999 [(714,p 0x2e520e44731458a41852082902),(2143,p 0x890838f18c5122106)] [])
theorem t115863_ok : checkTreeNode 12 85 11 [3,8,1,0,7,0,5,0,10,4,2] [] [] t115863 = true := by
  decide +kernel
def t115862 : CertTree := (.advance 0 2 t155838)
theorem t115862_ok : checkTreeNode 12 85 11 [3,8,1,0,7,0,5,10,0,4,2] [] [] t115862 = true := by
  dsimp only [t115862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155838_ok]
  decide +kernel
def t115861 : CertTree := (.dual 4 [(1,p 0x5d12107122106),(1,p 0x4d12107122106)] [])
theorem t115861_ok : checkTreeNode 12 85 11 [3,8,1,0,7,10,5,0,0,4,2] [] [] t115861 = true := by
  decide +kernel
def t115860 : CertTree := (.conflictDup 0 2 2 4)
theorem t115860_ok : checkTreeNode 12 85 11 [3,8,1,10,7,0,5,0,0,4,2] [] [] t115860 = true := by
  decide +kernel
def t115859 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t115859_ok : checkTreeNode 12 85 11 [3,8,1,0,7,0,5,0,0,4,2] [10] [] t115859 = true := by
  decide +kernel
def t115858 : CertTree := (.conflictDup 4 6 8 10)
theorem t115858_ok : checkTreeNode 12 85 11 [3,0,1,0,9,5,8,7,10,4,2] [] [] t115858 = true := by
  decide +kernel
def t115857 : CertTree := (.conflictDup 2 5 5 8)
theorem t115857_ok : checkTreeNode 12 85 11 [3,0,1,10,9,5,8,7,0,4,2] [] [] t115857 = true := by
  decide +kernel
def t115856 : CertTree := (.conflictDup 0 2 5 7)
theorem t115856_ok : checkTreeNode 12 85 11 [3,10,1,0,9,5,8,7,0,4,2] [] [] t115856 = true := by
  decide +kernel
def t115855 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115855_ok : checkTreeNode 12 85 11 [3,0,1,0,9,5,8,7,0,4,2] [10] [] t115855 = true := by
  decide +kernel
def t115854 : CertTree := (.conflictDup 6 8 8 11)
theorem t115854_ok : checkTreeNode 12 85 11 [3,0,1,0,8,5,9,7,10,4,2] [] [] t115854 = true := by
  decide +kernel
def t115853 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115853_ok : checkTreeNode 12 85 11 [3,0,1,10,8,5,9,7,0,4,2] [] [] t115853 = true := by
  decide +kernel
def t115852 : CertTree := (.conflictDup 0 3 5 7)
theorem t115852_ok : checkTreeNode 12 85 11 [3,10,1,0,8,5,9,7,0,4,2] [] [] t115852 = true := by
  decide +kernel
def t115851 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115851_ok : checkTreeNode 12 85 11 [3,0,1,0,8,5,9,7,0,4,2] [10] [] t115851 = true := by
  decide +kernel
def t115850 : CertTree := (.dual 10 [(1,p 0x1120e61a58a41842082102),(2,p 0x4473986922106),(2,p 0x294a)] [])
theorem t115850_ok : checkTreeNode 12 85 11 [3,8,1,0,0,5,0,7,10,4,2] [] [] t115850 = true := by
  decide +kernel
def t115849 : CertTree := (.dual 10001 [(1667,p 0x5c94a06922106),(3333,p 0x94a46922106)] [])
theorem t115849_ok : checkTreeNode 12 85 11 [3,8,1,0,0,5,10,7,0,4,2] [] [] t115849 = true := by
  decide +kernel
def t115848 : CertTree := (.advance 0 2 t155837)
theorem t115848_ok : checkTreeNode 12 85 11 [3,8,1,0,10,5,0,7,0,4,2] [] [] t115848 = true := by
  dsimp only [t115848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155837_ok]
  decide +kernel
def t115847 : CertTree := (.conflictDup 0 2 2 4)
theorem t115847_ok : checkTreeNode 12 85 11 [3,8,1,10,0,5,0,7,0,4,2] [] [] t115847 = true := by
  decide +kernel
def t115846 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t115846_ok : checkTreeNode 12 85 11 [3,8,1,0,0,5,0,7,0,4,2] [10] [] t115846 = true := by
  decide +kernel
def t115845 : CertTree := (.conflictDup 5 7 8 10)
theorem t115845_ok : checkTreeNode 12 85 11 [3,0,1,0,7,5,9,8,10,4,2] [] [] t115845 = true := by
  decide +kernel
def t115844 : CertTree := (.conflictDup 3 5 6 8)
theorem t115844_ok : checkTreeNode 12 85 11 [3,0,1,10,7,5,9,8,0,4,2] [] [] t115844 = true := by
  decide +kernel
def t115843 : CertTree := (.conflictDup 0 3 5 7)
theorem t115843_ok : checkTreeNode 12 85 11 [3,10,1,0,7,5,9,8,0,4,2] [] [] t115843 = true := by
  decide +kernel
def t115842 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115842_ok : checkTreeNode 12 85 11 [3,0,1,0,7,5,9,8,0,4,2] [10] [] t115842 = true := by
  decide +kernel
def t115841 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t115841_ok : checkTreeNode 12 85 11 [3,0,1,0,7,5,8,9,10,4,2] [] [] t115841 = true := by
  decide +kernel
def t115840 : CertTree := (.conflictDup 3 5 6 8)
theorem t115840_ok : checkTreeNode 12 85 11 [3,0,1,10,7,5,8,9,0,4,2] [] [] t115840 = true := by
  decide +kernel
def t115839 : CertTree := (.conflictDup 0 2 5 7)
theorem t115839_ok : checkTreeNode 12 85 11 [3,10,1,0,7,5,8,9,0,4,2] [] [] t115839 = true := by
  decide +kernel
def t115838 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115838_ok : checkTreeNode 12 85 11 [3,0,1,0,7,5,8,9,0,4,2] [10] [] t115838 = true := by
  decide +kernel
def t76725 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76725_ok : checkTreeNode 12 85 10 [3,0,1,0,8,0,5,9,7,4,2] [] [] t76725 = true := by
  decide +kernel
def t76724 : CertTree := (.dual 10000 [(312,p 0x2e5a0e2d0612828f1c83162882),(1251,p 0x990838b14830e1882),(625,p 0x990838910830e1882)] [])
theorem t76724_ok : checkTreeNode 12 85 10 [3,0,1,0,8,9,5,0,7,4,2] [] [] t76724 = true := by
  decide +kernel
def t76723 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t76723_ok : checkTreeNode 12 85 10 [3,0,1,9,8,0,5,0,7,4,2] [] [] t76723 = true := by
  decide +kernel
def t76722 : CertTree := (.conflictDup 0 3 8 11)
theorem t76722_ok : checkTreeNode 12 85 10 [3,9,1,0,8,0,5,0,7,4,2] [] [] t76722 = true := by
  decide +kernel
def t76721 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t76721_ok : checkTreeNode 12 85 10 [3,0,1,0,8,0,5,0,7,4,2] [9] [] t76721 = true := by
  decide +kernel
def t76720 : CertTree := (.conflictDup 5 7 8 10)
theorem t76720_ok : checkTreeNode 12 85 10 [3,0,1,0,0,8,5,7,9,4,2] [] [] t76720 = true := by
  decide +kernel
def t76719 : CertTree := (.branch false t115876 [(1,t115877),(3,t115878),(8,t115879)])
theorem t76719_ok : checkTreeNode 12 85 10 [3,0,1,0,9,8,5,7,0,4,2] [] [] t76719 = true := by
  dsimp only [t76719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115876_ok,t115877_ok,t115878_ok,t115879_ok]
  decide +kernel
def t76718 : CertTree := (.dual 40 [(3,p 0x5cb4a05a4e2d262239481ca3162882),(4,p 0x4a5214a50e1882)] [])
theorem t76718_ok : checkTreeNode 12 85 10 [3,0,1,9,0,8,5,7,0,4,2] [] [] t76718 = true := by
  decide +kernel
def t76717 : CertTree := (.conflictDup 0 2 6 8)
theorem t76717_ok : checkTreeNode 12 85 10 [3,9,1,0,0,8,5,7,0,4,2] [] [] t76717 = true := by
  decide +kernel
def t76716 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76716_ok : checkTreeNode 12 85 10 [3,0,1,0,0,8,5,7,0,4,2] [9] [] t76716 = true := by
  decide +kernel
def t76715 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76715_ok : checkTreeNode 12 85 10 [3,0,1,0,8,0,5,7,9,4,2] [] [] t76715 = true := by
  decide +kernel
def t76714 : CertTree := (.branch false t115872 [(1,t115873),(3,t115874),(8,t115875)])
theorem t76714_ok : checkTreeNode 12 85 10 [3,0,1,0,8,9,5,7,0,4,2] [] [] t76714 = true := by
  dsimp only [t76714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115872_ok,t115873_ok,t115874_ok,t115875_ok]
  decide +kernel
def t76713 : CertTree := (.dual 10000 [(117,p 0x5cb4a05a4e4c831439881cc3162882),(430,p 0x5cb4a05a4e4c8314398818c3162882),(117,p 0x5cb4a05a4e448314398818c3162882),(78,p 0x172d281693911cc5122082),(860,p 0x16948f18c50e1882),(195,p 0x4a521cc60e1882)] [])
theorem t76713_ok : checkTreeNode 12 85 10 [3,0,1,9,8,0,5,7,0,4,2] [] [] t76713 = true := by
  decide +kernel
def t76712 : CertTree := (.conflictDup 0 2 6 8)
theorem t76712_ok : checkTreeNode 12 85 10 [3,9,1,0,8,0,5,7,0,4,2] [] [] t76712 = true := by
  decide +kernel
def t76711 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76711_ok : checkTreeNode 12 85 10 [3,0,1,0,8,0,5,7,0,4,2] [9] [] t76711 = true := by
  decide +kernel
def t76710 : CertTree := (.conflictDup 6 8 8 10)
theorem t76710_ok : checkTreeNode 12 85 10 [3,0,1,0,0,7,5,8,9,4,2] [] [] t76710 = true := by
  decide +kernel
def t76709 : CertTree := (.dual 16 [(1,p 0x2e5a502d2716930f1c83162882),(2,p 0x14948910830e1882)] [])
theorem t76709_ok : checkTreeNode 12 85 10 [3,0,1,0,9,7,5,8,0,4,2] [] [] t76709 = true := by
  decide +kernel
def t76708 : CertTree := (.dual 40 [(3,p 0x5cb4a05a4e2d262239481ca3162882),(4,p 0x4a5214a50e1882)] [])
theorem t76708_ok : checkTreeNode 12 85 10 [3,0,1,9,0,7,5,8,0,4,2] [] [] t76708 = true := by
  decide +kernel
def t76707 : CertTree := (.conflictDup 0 3 6 8)
theorem t76707_ok : checkTreeNode 12 85 10 [3,9,1,0,0,7,5,8,0,4,2] [] [] t76707 = true := by
  decide +kernel
def t76706 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76706_ok : checkTreeNode 12 85 10 [3,0,1,0,0,7,5,8,0,4,2] [9] [] t76706 = true := by
  decide +kernel
def t76705 : CertTree := (.conflictDup 4 6 8 11)
theorem t76705_ok : checkTreeNode 12 85 10 [3,0,1,0,8,7,5,0,9,4,2] [] [] t76705 = true := by
  decide +kernel
def t76704 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2612929120831a3082),(1363,p 0x16948910830e1882)] [])
theorem t76704_ok : checkTreeNode 12 85 10 [3,0,1,0,8,7,5,9,0,4,2] [] [] t76704 = true := by
  decide +kernel
def t76703 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76703_ok : checkTreeNode 12 85 10 [3,0,1,9,8,7,5,0,0,4,2] [] [] t76703 = true := by
  decide +kernel
def t76702 : CertTree := (.conflictDup 0 2 5 7)
theorem t76702_ok : checkTreeNode 12 85 10 [3,9,1,0,8,7,5,0,0,4,2] [] [] t76702 = true := by
  decide +kernel
def t76701 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76701_ok : checkTreeNode 12 85 10 [3,0,1,0,8,7,5,0,0,4,2] [9] [] t76701 = true := by
  decide +kernel
def t76700 : CertTree := (.conflictDup 6 8 8 11)
theorem t76700_ok : checkTreeNode 12 85 10 [3,0,1,0,7,0,5,9,8,4,2] [] [] t76700 = true := by
  decide +kernel
def t76699 : CertTree := (.conflictDup 5 7 8 11)
theorem t76699_ok : checkTreeNode 12 85 10 [3,0,1,0,7,9,5,0,8,4,2] [] [] t76699 = true := by
  decide +kernel
def t76698 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t76698_ok : checkTreeNode 12 85 10 [3,0,1,9,7,0,5,0,8,4,2] [] [] t76698 = true := by
  decide +kernel
def t76697 : CertTree := (.conflictDup 0 2 8 10)
theorem t76697_ok : checkTreeNode 12 85 10 [3,9,1,0,7,0,5,0,8,4,2] [] [] t76697 = true := by
  decide +kernel
def t76696 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t76696_ok : checkTreeNode 12 85 10 [3,0,1,0,7,0,5,0,8,4,2] [9] [] t76696 = true := by
  decide +kernel
def t76695 : CertTree := (.conflictDup 6 8 8 10)
theorem t76695_ok : checkTreeNode 12 85 10 [3,0,1,0,7,0,5,8,9,4,2] [] [] t76695 = true := by
  decide +kernel
def t76694 : CertTree := (.branch false t115868 [(1,t115869),(3,t115870),(8,t115871)])
theorem t76694_ok : checkTreeNode 12 85 10 [3,0,1,0,7,9,5,8,0,4,2] [] [] t76694 = true := by
  dsimp only [t76694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115868_ok,t115869_ok,t115870_ok,t115871_ok]
  decide +kernel
def t76693 : CertTree := (.dual 10000 [(117,p 0x5cb4a05a4e4c831439881cc3162882),(430,p 0x5cb4a05a4e4c8314398818c3162882),(117,p 0x5cb4a05a4e448314398818c3162882),(78,p 0x172d281693911cc5122082),(860,p 0x16948f18c50e1882),(195,p 0x4a521cc60e1882)] [])
theorem t76693_ok : checkTreeNode 12 85 10 [3,0,1,9,7,0,5,8,0,4,2] [] [] t76693 = true := by
  decide +kernel
def t76692 : CertTree := (.conflictDup 0 3 6 8)
theorem t76692_ok : checkTreeNode 12 85 10 [3,9,1,0,7,0,5,8,0,4,2] [] [] t76692 = true := by
  decide +kernel
def t76691 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76691_ok : checkTreeNode 12 85 10 [3,0,1,0,7,0,5,8,0,4,2] [9] [] t76691 = true := by
  decide +kernel
def t76690 : CertTree := (.conflictDup 4 6 8 11)
theorem t76690_ok : checkTreeNode 12 85 10 [3,0,1,0,7,8,5,0,9,4,2] [] [] t76690 = true := by
  decide +kernel
def t76689 : CertTree := (.branch false t115864 [(1,t115865),(3,t115866),(8,t115867)])
theorem t76689_ok : checkTreeNode 12 85 10 [3,0,1,0,7,8,5,9,0,4,2] [] [] t76689 = true := by
  dsimp only [t76689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115864_ok,t115865_ok,t115866_ok,t115867_ok]
  decide +kernel
def t76688 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76688_ok : checkTreeNode 12 85 10 [3,0,1,9,7,8,5,0,0,4,2] [] [] t76688 = true := by
  decide +kernel
def t76687 : CertTree := (.conflictDup 0 3 5 7)
theorem t76687_ok : checkTreeNode 12 85 10 [3,9,1,0,7,8,5,0,0,4,2] [] [] t76687 = true := by
  decide +kernel
def t76686 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76686_ok : checkTreeNode 12 85 10 [3,0,1,0,7,8,5,0,0,4,2] [9] [] t76686 = true := by
  decide +kernel
def t76685 : CertTree := (.branch false t115859 [(3,t115860),(5,t115861),(7,t115862),(8,t115863)])
theorem t76685_ok : checkTreeNode 12 85 10 [3,8,1,0,7,0,5,0,0,4,2] [] [] t76685 = true := by
  dsimp only [t76685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115859_ok,t115860_ok,t115861_ok,t115862_ok,t115863_ok]
  decide +kernel
def t76684 : CertTree := (.conflictDup 6 8 8 11)
theorem t76684_ok : checkTreeNode 12 85 10 [3,0,1,0,0,5,8,7,9,4,2] [] [] t76684 = true := by
  decide +kernel
def t76683 : CertTree := (.branch false t115855 [(1,t115856),(3,t115857),(8,t115858)])
theorem t76683_ok : checkTreeNode 12 85 10 [3,0,1,0,9,5,8,7,0,4,2] [] [] t76683 = true := by
  dsimp only [t76683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115855_ok,t115856_ok,t115857_ok,t115858_ok]
  decide +kernel
def t76682 : CertTree := (.dual 5001 [(682,p 0x2e5a5025271e314818a3122082),(227,p 0x4a5214a50e1882)] [])
theorem t76682_ok : checkTreeNode 12 85 10 [3,0,1,9,0,5,8,7,0,4,2] [] [] t76682 = true := by
  decide +kernel
def t76681 : CertTree := (.conflictDup 0 3 5 7)
theorem t76681_ok : checkTreeNode 12 85 10 [3,9,1,0,0,5,8,7,0,4,2] [] [] t76681 = true := by
  decide +kernel
def t76680 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76680_ok : checkTreeNode 12 85 10 [3,0,1,0,0,5,8,7,0,4,2] [9] [] t76680 = true := by
  decide +kernel
def t76679 : CertTree := (.conflictDup 4 6 8 10)
theorem t76679_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,0,7,9,4,2] [] [] t76679 = true := by
  decide +kernel
def t76678 : CertTree := (.branch false t115851 [(1,t115852),(3,t115853),(8,t115854)])
theorem t76678_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,9,7,0,4,2] [] [] t76678 = true := by
  dsimp only [t76678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115851_ok,t115852_ok,t115853_ok,t115854_ok]
  decide +kernel
def t76677 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76677_ok : checkTreeNode 12 85 10 [3,0,1,9,8,5,0,7,0,4,2] [] [] t76677 = true := by
  decide +kernel
def t76676 : CertTree := (.conflictDup 0 3 4 6)
theorem t76676_ok : checkTreeNode 12 85 10 [3,9,1,0,8,5,0,7,0,4,2] [] [] t76676 = true := by
  decide +kernel
def t76675 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76675_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,0,7,0,4,2] [9] [] t76675 = true := by
  decide +kernel
def t76674 : CertTree := (.branch false t115846 [(3,t115847),(4,t115848),(6,t115849),(8,t115850)])
theorem t76674_ok : checkTreeNode 12 85 10 [3,8,1,0,0,5,0,7,0,4,2] [] [] t76674 = true := by
  dsimp only [t76674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115846_ok,t115847_ok,t115848_ok,t115849_ok,t115850_ok]
  decide +kernel
def t76673 : CertTree := (.conflictDup 6 8 8 11)
theorem t76673_ok : checkTreeNode 12 85 10 [3,0,1,0,0,5,7,8,9,4,2] [] [] t76673 = true := by
  decide +kernel
def t76672 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2612929120831a3082),(1363,p 0x16948910830e1882)] [])
theorem t76672_ok : checkTreeNode 12 85 10 [3,0,1,0,9,5,7,8,0,4,2] [] [] t76672 = true := by
  decide +kernel
def t76671 : CertTree := (.dual 5001 [(682,p 0x2e5a5025271e314818a3122082),(227,p 0x4a5214a50e1882)] [])
theorem t76671_ok : checkTreeNode 12 85 10 [3,0,1,9,0,5,7,8,0,4,2] [] [] t76671 = true := by
  decide +kernel
def t76670 : CertTree := (.conflictDup 0 2 5 7)
theorem t76670_ok : checkTreeNode 12 85 10 [3,9,1,0,0,5,7,8,0,4,2] [] [] t76670 = true := by
  decide +kernel
def t76669 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76669_ok : checkTreeNode 12 85 10 [3,0,1,0,0,5,7,8,0,4,2] [9] [] t76669 = true := by
  decide +kernel
def t76668 : CertTree := (.conflictDup 4 6 8 10)
theorem t76668_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,7,0,9,4,2] [] [] t76668 = true := by
  decide +kernel
def t76667 : CertTree := (.dual 10006 [(417,p 0x5cb4a05a4e2d2616929120831e3882),(1250,p 0x16948910830e1882)] [])
theorem t76667_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,7,9,0,4,2] [] [] t76667 = true := by
  decide +kernel
def t76666 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76666_ok : checkTreeNode 12 85 10 [3,0,1,9,8,5,7,0,0,4,2] [] [] t76666 = true := by
  decide +kernel
def t76665 : CertTree := (.conflictDup 0 2 5 7)
theorem t76665_ok : checkTreeNode 12 85 10 [3,9,1,0,8,5,7,0,0,4,2] [] [] t76665 = true := by
  decide +kernel
def t76664 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76664_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,7,0,0,4,2] [9] [] t76664 = true := by
  decide +kernel
def t76663 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76663_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,0,8,9,4,2] [] [] t76663 = true := by
  decide +kernel
def t76662 : CertTree := (.branch false t115842 [(1,t115843),(3,t115844),(8,t115845)])
theorem t76662_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,9,8,0,4,2] [] [] t76662 = true := by
  dsimp only [t76662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115842_ok,t115843_ok,t115844_ok,t115845_ok]
  decide +kernel
def t76661 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76661_ok : checkTreeNode 12 85 10 [3,0,1,9,7,5,0,8,0,4,2] [] [] t76661 = true := by
  decide +kernel
def t76660 : CertTree := (.conflictDup 0 2 4 6)
theorem t76660_ok : checkTreeNode 12 85 10 [3,9,1,0,7,5,0,8,0,4,2] [] [] t76660 = true := by
  decide +kernel
def t76659 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76659_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,0,8,0,4,2] [9] [] t76659 = true := by
  decide +kernel
def t76658 : CertTree := (.conflictDup 5 7 8 10)
theorem t76658_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,8,0,9,4,2] [] [] t76658 = true := by
  decide +kernel
def t76657 : CertTree := (.branch false t115838 [(1,t115839),(3,t115840),(8,t115841)])
theorem t76657_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,8,9,0,4,2] [] [] t76657 = true := by
  dsimp only [t76657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115838_ok,t115839_ok,t115840_ok,t115841_ok]
  decide +kernel
def t76656 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76656_ok : checkTreeNode 12 85 10 [3,0,1,9,7,5,8,0,0,4,2] [] [] t76656 = true := by
  decide +kernel
def t76655 : CertTree := (.conflictDup 0 3 5 7)
theorem t76655_ok : checkTreeNode 12 85 10 [3,9,1,0,7,5,8,0,0,4,2] [] [] t76655 = true := by
  decide +kernel
def t76654 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76654_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,8,0,0,4,2] [9] [] t76654 = true := by
  decide +kernel
def t41484 : CertTree := (.conflictDup 6 8 8 11)
theorem t41484_ok : checkTreeNode 12 85 9 [3,0,1,0,0,0,5,8,7,4,2] [] [] t41484 = true := by
  decide +kernel
def t41483 : CertTree := (.conflictDup 5 7 8 11)
theorem t41483_ok : checkTreeNode 12 85 9 [3,0,1,0,0,8,5,0,7,4,2] [] [] t41483 = true := by
  decide +kernel
def t41482 : CertTree := (.branch false t76721 [(1,t76722),(3,t76723),(5,t76724),(7,t76725)])
theorem t41482_ok : checkTreeNode 12 85 9 [3,0,1,0,8,0,5,0,7,4,2] [] [] t41482 = true := by
  dsimp only [t41482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76721_ok,t76722_ok,t76723_ok,t76724_ok,t76725_ok]
  decide +kernel
def t41481 : CertTree := (.dual 10002 [(147,p 0x5cb41c99e39481ca3162882),(1029,p 0x5c941c89e314814a3122082),(442,p 0x4c841c79e294814a3122082)] [])
theorem t41481_ok : checkTreeNode 12 85 9 [3,0,1,8,0,0,5,0,7,4,2] [] [] t41481 = true := by
  decide +kernel
def t41480 : CertTree := (.conflictDup 0 2 8 10)
theorem t41480_ok : checkTreeNode 12 85 9 [3,8,1,0,0,0,5,0,7,4,2] [] [] t41480 = true := by
  decide +kernel
def t41479 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t41479_ok : checkTreeNode 12 85 9 [3,0,1,0,0,0,5,0,7,4,2] [8] [] t41479 = true := by
  decide +kernel
def t41478 : CertTree := (.conflictDup 6 8 8 10)
theorem t41478_ok : checkTreeNode 12 85 9 [3,0,1,0,0,0,5,7,8,4,2] [] [] t41478 = true := by
  decide +kernel
def t41477 : CertTree := (.branch false t76716 [(1,t76717),(3,t76718),(4,t76719),(8,t76720)])
theorem t41477_ok : checkTreeNode 12 85 9 [3,0,1,0,0,8,5,7,0,4,2] [] [] t41477 = true := by
  dsimp only [t41477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76716_ok,t76717_ok,t76718_ok,t76719_ok,t76720_ok]
  decide +kernel
def t41476 : CertTree := (.branch false t76711 [(1,t76712),(3,t76713),(5,t76714),(8,t76715)])
theorem t41476_ok : checkTreeNode 12 85 9 [3,0,1,0,8,0,5,7,0,4,2] [] [] t41476 = true := by
  dsimp only [t41476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76711_ok,t76712_ok,t76713_ok,t76714_ok,t76715_ok]
  decide +kernel
def t41475 : CertTree := (.dual 50 [(2,p 0xb96940b49c9a239481ca3162882),(5,p 0xb94940949c89e294814a3122082),(1,p 0xf14a50e1882)] [])
theorem t41475_ok : checkTreeNode 12 85 9 [3,0,1,8,0,0,5,7,0,4,2] [] [] t41475 = true := by
  decide +kernel
def t41474 : CertTree := (.conflictDup 0 3 6 8)
theorem t41474_ok : checkTreeNode 12 85 9 [3,8,1,0,0,0,5,7,0,4,2] [] [] t41474 = true := by
  decide +kernel
def t41473 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41473_ok : checkTreeNode 12 85 9 [3,0,1,0,0,0,5,7,0,4,2] [8] [] t41473 = true := by
  decide +kernel
def t41472 : CertTree := (.conflictDup 5 7 8 10)
theorem t41472_ok : checkTreeNode 12 85 9 [3,0,1,0,0,7,5,0,8,4,2] [] [] t41472 = true := by
  decide +kernel
def t41471 : CertTree := (.branch false t76706 [(1,t76707),(3,t76708),(4,t76709),(8,t76710)])
theorem t41471_ok : checkTreeNode 12 85 9 [3,0,1,0,0,7,5,8,0,4,2] [] [] t41471 = true := by
  dsimp only [t41471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76706_ok,t76707_ok,t76708_ok,t76709_ok,t76710_ok]
  decide +kernel
def t41470 : CertTree := (.branch false t76701 [(1,t76702),(3,t76703),(7,t76704),(8,t76705)])
theorem t41470_ok : checkTreeNode 12 85 9 [3,0,1,0,8,7,5,0,0,4,2] [] [] t41470 = true := by
  dsimp only [t41470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76701_ok,t76702_ok,t76703_ok,t76704_ok,t76705_ok]
  decide +kernel
def t41469 : CertTree := (.dual 10002 [(1111,p 0xbae4a0e21061e314818a3122082),(556,p 0xba6420e21061a294814a3122082)] [])
theorem t41469_ok : checkTreeNode 12 85 9 [3,0,1,8,0,7,5,0,0,4,2] [] [] t41469 = true := by
  decide +kernel
def t41468 : CertTree := (.conflictDup 0 3 5 7)
theorem t41468_ok : checkTreeNode 12 85 9 [3,8,1,0,0,7,5,0,0,4,2] [] [] t41468 = true := by
  decide +kernel
def t41467 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t41467_ok : checkTreeNode 12 85 9 [3,0,1,0,0,7,5,0,0,4,2] [8] [] t41467 = true := by
  decide +kernel
def t41466 : CertTree := (.branch false t76696 [(1,t76697),(3,t76698),(5,t76699),(7,t76700)])
theorem t41466_ok : checkTreeNode 12 85 9 [3,0,1,0,7,0,5,0,8,4,2] [] [] t41466 = true := by
  dsimp only [t41466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76696_ok,t76697_ok,t76698_ok,t76699_ok,t76700_ok]
  decide +kernel
def t41465 : CertTree := (.branch false t76691 [(1,t76692),(3,t76693),(5,t76694),(8,t76695)])
theorem t41465_ok : checkTreeNode 12 85 9 [3,0,1,0,7,0,5,8,0,4,2] [] [] t41465 = true := by
  dsimp only [t41465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76691_ok,t76692_ok,t76693_ok,t76694_ok,t76695_ok]
  decide +kernel
def t41464 : CertTree := (.branch false t76686 [(1,t76687),(3,t76688),(7,t76689),(8,t76690)])
theorem t41464_ok : checkTreeNode 12 85 9 [3,0,1,0,7,8,5,0,0,4,2] [] [] t41464 = true := by
  dsimp only [t41464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76686_ok,t76687_ok,t76688_ok,t76689_ok,t76690_ok]
  decide +kernel
def t41463 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41463_ok : checkTreeNode 12 85 9 [3,0,1,8,7,0,5,0,0,4,2] [] [] t41463 = true := by
  decide +kernel
def t41462 : CertTree := (.advance 1 3 t76685)
theorem t41462_ok : checkTreeNode 12 85 9 [3,8,1,0,7,0,5,0,0,4,2] [] [] t41462 = true := by
  dsimp only [t41462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76685_ok]
  decide +kernel
def t41461 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41461_ok : checkTreeNode 12 85 9 [3,0,1,0,7,0,5,0,0,4,2] [8] [] t41461 = true := by
  decide +kernel
def t41460 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t41460_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,0,7,8,4,2] [] [] t41460 = true := by
  decide +kernel
def t41459 : CertTree := (.branch false t76680 [(1,t76681),(3,t76682),(4,t76683),(8,t76684)])
theorem t41459_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,8,7,0,4,2] [] [] t41459 = true := by
  dsimp only [t41459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76680_ok,t76681_ok,t76682_ok,t76683_ok,t76684_ok]
  decide +kernel
def t41458 : CertTree := (.branch false t76675 [(1,t76676),(3,t76677),(6,t76678),(8,t76679)])
theorem t41458_ok : checkTreeNode 12 85 9 [3,0,1,0,8,5,0,7,0,4,2] [] [] t41458 = true := by
  dsimp only [t41458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76675_ok,t76676_ok,t76677_ok,t76678_ok,t76679_ok]
  decide +kernel
def t41457 : CertTree := (.dual 10003 [(70,p 0xb9694172ce622414820a31e3082),(210,p 0xb96941320e61e314818a3122082),(979,p 0xb96941320e61e314814a3122082),(210,p 0xb92941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t41457_ok : checkTreeNode 12 85 9 [3,0,1,8,0,5,0,7,0,4,2] [] [] t41457 = true := by
  decide +kernel
def t41456 : CertTree := (.advance 1 3 t76674)
theorem t41456_ok : checkTreeNode 12 85 9 [3,8,1,0,0,5,0,7,0,4,2] [] [] t41456 = true := by
  dsimp only [t41456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76674_ok]
  decide +kernel
def t41455 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41455_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,0,7,0,4,2] [8] [] t41455 = true := by
  decide +kernel
def t41454 : CertTree := (.conflictDup 5 7 8 10)
theorem t41454_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,7,0,8,4,2] [] [] t41454 = true := by
  decide +kernel
def t41453 : CertTree := (.branch false t76669 [(1,t76670),(3,t76671),(4,t76672),(8,t76673)])
theorem t41453_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,7,8,0,4,2] [] [] t41453 = true := by
  dsimp only [t41453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76669_ok,t76670_ok,t76671_ok,t76672_ok,t76673_ok]
  decide +kernel
def t41452 : CertTree := (.branch false t76664 [(1,t76665),(3,t76666),(7,t76667),(8,t76668)])
theorem t41452_ok : checkTreeNode 12 85 9 [3,0,1,0,8,5,7,0,0,4,2] [] [] t41452 = true := by
  dsimp only [t41452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76664_ok,t76665_ok,t76666_ok,t76667_ok,t76668_ok]
  decide +kernel
def t41451 : CertTree := (.dual 10002 [(1111,p 0xbae4a0e21061e314818a3122082),(556,p 0xba6420e21061a294814a3122082)] [])
theorem t41451_ok : checkTreeNode 12 85 9 [3,0,1,8,0,5,7,0,0,4,2] [] [] t41451 = true := by
  decide +kernel
def t41450 : CertTree := (.conflictDup 0 3 5 7)
theorem t41450_ok : checkTreeNode 12 85 9 [3,8,1,0,0,5,7,0,0,4,2] [] [] t41450 = true := by
  decide +kernel
def t41449 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t41449_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,7,0,0,4,2] [8] [] t41449 = true := by
  decide +kernel
def t41448 : CertTree := (.conflictDup 4 6 8 10)
theorem t41448_ok : checkTreeNode 12 85 9 [3,0,1,0,7,5,0,0,8,4,2] [] [] t41448 = true := by
  decide +kernel
def t41447 : CertTree := (.branch false t76659 [(1,t76660),(3,t76661),(6,t76662),(8,t76663)])
theorem t41447_ok : checkTreeNode 12 85 9 [3,0,1,0,7,5,0,8,0,4,2] [] [] t41447 = true := by
  dsimp only [t41447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76659_ok,t76660_ok,t76661_ok,t76662_ok,t76663_ok]
  decide +kernel
def t41446 : CertTree := (.branch false t76654 [(1,t76655),(3,t76656),(7,t76657),(8,t76658)])
theorem t41446_ok : checkTreeNode 12 85 9 [3,0,1,0,7,5,8,0,0,4,2] [] [] t41446 = true := by
  dsimp only [t41446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76654_ok,t76655_ok,t76656_ok,t76657_ok,t76658_ok]
  decide +kernel
def t41445 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41445_ok : checkTreeNode 12 85 9 [3,0,1,8,7,5,0,0,0,4,2] [] [] t41445 = true := by
  decide +kernel
def t41444 : CertTree := (.conflictDup 0 3 4 6)
theorem t41444_ok : checkTreeNode 12 85 9 [3,8,1,0,7,5,0,0,0,4,2] [] [] t41444 = true := by
  decide +kernel
def t41443 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41443_ok : checkTreeNode 12 85 9 [3,0,1,0,7,5,0,0,0,4,2] [8] [] t41443 = true := by
  decide +kernel
def t20498 : CertTree := (.branch false t41479 [(1,t41480),(3,t41481),(4,t41482),(5,t41483),(7,t41484)])
theorem t20498_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,5,0,7,4,2] [] [] t20498 = true := by
  dsimp only [t20498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41479_ok,t41480_ok,t41481_ok,t41482_ok,t41483_ok,t41484_ok]
  decide +kernel
def t20497 : CertTree := (.branch false t41473 [(1,t41474),(3,t41475),(4,t41476),(5,t41477),(8,t41478)])
theorem t20497_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,5,7,0,4,2] [] [] t20497 = true := by
  dsimp only [t20497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41473_ok,t41474_ok,t41475_ok,t41476_ok,t41477_ok,t41478_ok]
  decide +kernel
def t20496 : CertTree := (.branch false t41467 [(1,t41468),(3,t41469),(4,t41470),(7,t41471),(8,t41472)])
theorem t20496_ok : checkTreeNode 12 85 8 [3,0,1,0,0,7,5,0,0,4,2] [] [] t20496 = true := by
  dsimp only [t20496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41467_ok,t41468_ok,t41469_ok,t41470_ok,t41471_ok,t41472_ok]
  decide +kernel
def t20495 : CertTree := (.branch false t41461 [(1,t41462),(3,t41463),(5,t41464),(7,t41465),(8,t41466)])
theorem t20495_ok : checkTreeNode 12 85 8 [3,0,1,0,7,0,5,0,0,4,2] [] [] t20495 = true := by
  dsimp only [t20495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41461_ok,t41462_ok,t41463_ok,t41464_ok,t41465_ok,t41466_ok]
  decide +kernel
def t20494 : CertTree := (.dual 10002 [(833,p 0x175c941c89e314818a3122082),(417,p 0x175c941c89e314814a3122082),(417,p 0x1744841c89a294814a3122082)] [])
theorem t20494_ok : checkTreeNode 12 85 8 [3,0,1,7,0,0,5,0,0,4,2] [] [] t20494 = true := by
  decide +kernel
def t20493 : CertTree := (.dual 20 [(1,p 0x174c841c79e58a41842082102),(4,p 0x5d121071e6922106),(2,p 0x55121071a5922106),(2,p 0x84206962108),(3,p 0x8420294a)] [])
theorem t20493_ok : checkTreeNode 12 85 8 [3,7,1,0,0,0,5,0,0,4,2] [] [] t20493 = true := by
  decide +kernel
def t20492 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t20492_ok : checkTreeNode 12 85 8 [3,0,1,0,0,0,5,0,0,4,2] [7] [] t20492 = true := by
  decide +kernel
def t20491 : CertTree := (.dual 10000 [(294,p 0xbae59cc44f1c83162882),(588,p 0xba641cc3cd1883121882),(883,p 0x99e39cc34910830e1882),(294,p 0x89e39cc34910830e1882)] [])
theorem t20491_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,0,0,7,4,2] [] [] t20491 = true := by
  decide +kernel
def t20490 : CertTree := (.branch false t41455 [(1,t41456),(3,t41457),(4,t41458),(6,t41459),(8,t41460)])
theorem t20490_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,0,7,0,4,2] [] [] t20490 = true := by
  dsimp only [t20490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41455_ok,t41456_ok,t41457_ok,t41458_ok,t41459_ok,t41460_ok]
  decide +kernel
def t20489 : CertTree := (.branch false t41449 [(1,t41450),(3,t41451),(4,t41452),(7,t41453),(8,t41454)])
theorem t20489_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,7,0,0,4,2] [] [] t20489 = true := by
  dsimp only [t20489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41449_ok,t41450_ok,t41451_ok,t41452_ok,t41453_ok,t41454_ok]
  decide +kernel
def t20488 : CertTree := (.branch false t41443 [(1,t41444),(3,t41445),(6,t41446),(7,t41447),(8,t41448)])
theorem t20488_ok : checkTreeNode 12 85 8 [3,0,1,0,7,5,0,0,0,4,2] [] [] t20488 = true := by
  dsimp only [t20488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41443_ok,t41444_ok,t41445_ok,t41446_ok,t41447_ok,t41448_ok]
  decide +kernel
def t20487 : CertTree := (.dual 10002 [(333,p 0x175d320e61e314818a3122082),(834,p 0x175d320e61e314814a3122082),(333,p 0x174d120e61e314814a3122082),(167,p 0x1745120e61a294814a3122082)] [])
theorem t20487_ok : checkTreeNode 12 85 8 [3,0,1,7,0,5,0,0,0,4,2] [] [] t20487 = true := by
  decide +kernel
def t20486 : CertTree := (.dual 10000 [(3333,p 0x5d13c73986922106),(3334,p 0x111ce7162108)] [])
theorem t20486_ok : checkTreeNode 12 85 8 [3,7,1,0,0,5,0,0,0,4,2] [] [] t20486 = true := by
  decide +kernel
def t20485 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t20485_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,0,0,0,4,2] [7] [] t20485 = true := by
  decide +kernel
def t9489 : CertTree := (.branch false t20492 [(1,t20493),(3,t20494),(4,t20495),(5,t20496),(7,t20497),(8,t20498)])
theorem t9489_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,5,0,0,4,2] [] [] t9489 = true := by
  dsimp only [t9489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20492_ok,t20493_ok,t20494_ok,t20495_ok,t20496_ok,t20497_ok,t20498_ok]
  decide +kernel
def t9488 : CertTree := (.branch false t20485 [(1,t20486),(3,t20487),(4,t20488),(6,t20489),(7,t20490),(8,t20491)])
theorem t9488_ok : checkTreeNode 12 85 7 [3,0,1,0,0,5,0,0,0,4,2] [] [] t9488 = true := by
  dsimp only [t9488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20485_ok,t20486_ok,t20487_ok,t20488_ok,t20489_ok,t20490_ok,t20491_ok]
  decide +kernel
def t3756 : CertTree := (.advance 9 11 t9489)
theorem t3756_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,5,0,0,4,2] [] [] t3756 = true := by
  dsimp only [t3756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9489_ok]
  decide +kernel
def t3755 : CertTree := (.advance 9 11 t9488)
theorem t3755_ok : checkTreeNode 12 85 6 [3,0,1,0,0,5,0,0,0,4,2] [] [] t3755 = true := by
  dsimp only [t3755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9488_ok]
  decide +kernel
end Pure12L85
