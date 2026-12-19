import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208906 : CertTree := (.conflictDup 2 5 7 11)
theorem t208906_ok : checkTreeNode 12 85 16 [1,12,10,9,7,14,4,15,6,2,3] [] [] t208906 = true := by
  decide +kernel
def t208905 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208905_ok : checkTreeNode 12 85 16 [1,12,10,9,7,14,4,0,6,2,3] [15] [] t208905 = true := by
  decide +kernel
def t203970 : CertTree := (.conflictDup 1 3 7 10)
theorem t203970_ok : checkTreeNode 12 85 15 [1,12,10,9,7,0,4,14,6,2,3] [] [] t203970 = true := by
  decide +kernel
def t203969 : CertTree := (.branch false t208905 [(7,t208906)])
theorem t203969_ok : checkTreeNode 12 85 15 [1,12,10,9,7,14,4,0,6,2,3] [] [] t203969 = true := by
  dsimp only [t203969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208905_ok,t208906_ok]
  decide +kernel
def t203968 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203968_ok : checkTreeNode 12 85 15 [1,12,10,9,7,0,4,0,6,2,3] [14] [] t203968 = true := by
  decide +kernel
def t203967 : CertTree := (.conflictDup 0 3 7 10)
theorem t203967_ok : checkTreeNode 12 85 15 [1,12,9,10,7,0,4,14,6,2,3] [] [] t203967 = true := by
  decide +kernel
def t203966 : CertTree := (.conflictDup 1 3 4 6)
theorem t203966_ok : checkTreeNode 12 85 15 [1,12,9,10,7,14,4,0,6,2,3] [] [] t203966 = true := by
  decide +kernel
def t203965 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203965_ok : checkTreeNode 12 85 15 [1,12,9,10,7,0,4,0,6,2,3] [14] [] t203965 = true := by
  decide +kernel
def t191995 : CertTree := (.branch false t203968 [(5,t203969),(7,t203970)])
theorem t191995_ok : checkTreeNode 12 85 14 [1,12,10,9,7,0,4,0,6,2,3] [] [] t191995 = true := by
  dsimp only [t191995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203968_ok,t203969_ok,t203970_ok]
  decide +kernel
def t191994 : CertTree := (.branch false t203965 [(5,t203966),(7,t203967)])
theorem t191994_ok : checkTreeNode 12 85 14 [1,12,9,10,7,0,4,0,6,2,3] [] [] t191994 = true := by
  dsimp only [t191994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203965_ok,t203966_ok,t203967_ok]
  decide +kernel
def t191993 : CertTree := (.conflictDup 4 6 7 10)
theorem t191993_ok : checkTreeNode 12 85 14 [1,0,7,10,9,12,4,13,6,2,3] [] [] t191993 = true := by
  decide +kernel
def t191992 : CertTree := (.conflictDup 0 3 4 6)
theorem t191992_ok : checkTreeNode 12 85 14 [1,13,7,10,9,12,4,0,6,2,3] [] [] t191992 = true := by
  decide +kernel
def t191991 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191991_ok : checkTreeNode 12 85 14 [1,0,7,10,9,12,4,0,6,2,3] [13] [] t191991 = true := by
  decide +kernel
def t167875 : CertTree := (.conflictDup 3 5 6 8)
theorem t167875_ok : checkTreeNode 12 85 13 [1,0,10,9,7,0,4,12,6,2,3] [] [] t167875 = true := by
  decide +kernel
def t167874 : CertTree := (.conflictDup 3 5 5 7)
theorem t167874_ok : checkTreeNode 12 85 13 [1,0,10,9,7,12,4,0,6,2,3] [] [] t167874 = true := by
  decide +kernel
def t167873 : CertTree := (.advance 0 2 t191995)
theorem t167873_ok : checkTreeNode 12 85 13 [1,12,10,9,7,0,4,0,6,2,3] [] [] t167873 = true := by
  dsimp only [t167873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191995_ok]
  decide +kernel
def t167872 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t167872_ok : checkTreeNode 12 85 13 [1,0,10,9,7,0,4,0,6,2,3] [12] [] t167872 = true := by
  decide +kernel
def t167871 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t167871_ok : checkTreeNode 12 85 13 [1,0,9,0,7,10,4,12,6,2,3] [] [] t167871 = true := by
  decide +kernel
def t167870 : CertTree := (.conflictDup 2 4 4 7)
theorem t167870_ok : checkTreeNode 12 85 13 [1,0,9,12,7,10,4,0,6,2,3] [] [] t167870 = true := by
  decide +kernel
def t167869 : CertTree := (.conflictDup 1 3 4 7)
theorem t167869_ok : checkTreeNode 12 85 13 [1,12,9,0,7,10,4,0,6,2,3] [] [] t167869 = true := by
  decide +kernel
def t167868 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t167868_ok : checkTreeNode 12 85 13 [1,0,9,0,7,10,4,0,6,2,3] [12] [] t167868 = true := by
  decide +kernel
def t167867 : CertTree := (.dual 48 [(2,p 0x4c8314398818c3162882),(3,p 0x22398a18c4122082),(3,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t167867_ok : checkTreeNode 12 85 13 [1,0,9,10,7,0,4,12,6,2,3] [] [] t167867 = true := by
  decide +kernel
def t167866 : CertTree := (.conflictDup 2 4 4 6)
theorem t167866_ok : checkTreeNode 12 85 13 [1,0,9,10,7,12,4,0,6,2,3] [] [] t167866 = true := by
  decide +kernel
def t167865 : CertTree := (.advance 0 2 t191994)
theorem t167865_ok : checkTreeNode 12 85 13 [1,12,9,10,7,0,4,0,6,2,3] [] [] t167865 = true := by
  dsimp only [t167865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191994_ok]
  decide +kernel
def t167864 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t167864_ok : checkTreeNode 12 85 13 [1,0,9,10,7,0,4,0,6,2,3] [12] [] t167864 = true := by
  decide +kernel
def t167863 : CertTree := (.conflictDup 4 7 7 11)
theorem t167863_ok : checkTreeNode 12 85 13 [1,0,7,0,10,9,4,12,6,2,3] [] [] t167863 = true := by
  decide +kernel
def t167862 : CertTree := (.conflictDup 2 4 4 6)
theorem t167862_ok : checkTreeNode 12 85 13 [1,0,7,12,10,9,4,0,6,2,3] [] [] t167862 = true := by
  decide +kernel
def t167861 : CertTree := (.conflictDup 0 2 5 7)
theorem t167861_ok : checkTreeNode 12 85 13 [1,12,7,0,10,9,4,0,6,2,3] [] [] t167861 = true := by
  decide +kernel
def t167860 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t167860_ok : checkTreeNode 12 85 13 [1,0,7,0,10,9,4,0,6,2,3] [12] [] t167860 = true := by
  decide +kernel
def t167859 : CertTree := (.conflictDup 4 7 7 11)
theorem t167859_ok : checkTreeNode 12 85 13 [1,0,7,0,9,10,4,12,6,2,3] [] [] t167859 = true := by
  decide +kernel
def t167858 : CertTree := (.conflictDup 2 4 4 6)
theorem t167858_ok : checkTreeNode 12 85 13 [1,0,7,12,9,10,4,0,6,2,3] [] [] t167858 = true := by
  decide +kernel
def t167857 : CertTree := (.conflictDup 1 3 4 6)
theorem t167857_ok : checkTreeNode 12 85 13 [1,12,7,0,9,10,4,0,6,2,3] [] [] t167857 = true := by
  decide +kernel
def t167856 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t167856_ok : checkTreeNode 12 85 13 [1,0,7,0,9,10,4,0,6,2,3] [12] [] t167856 = true := by
  decide +kernel
def t167855 : CertTree := (.dual 48 [(2,p 0x4c8314398818c3162882),(3,p 0x22398a18c4122082),(3,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t167855_ok : checkTreeNode 12 85 13 [1,0,7,10,9,0,4,12,6,2,3] [] [] t167855 = true := by
  decide +kernel
def t167854 : CertTree := (.branch false t191991 [(1,t191992),(7,t191993)])
theorem t167854_ok : checkTreeNode 12 85 13 [1,0,7,10,9,12,4,0,6,2,3] [] [] t167854 = true := by
  dsimp only [t167854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191991_ok,t191992_ok,t191993_ok]
  decide +kernel
def t167853 : CertTree := (.conflictDup 1 3 3 5)
theorem t167853_ok : checkTreeNode 12 85 13 [1,12,7,10,9,0,4,0,6,2,3] [] [] t167853 = true := by
  decide +kernel
def t167852 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t167852_ok : checkTreeNode 12 85 13 [1,0,7,10,9,0,4,0,6,2,3] [12] [] t167852 = true := by
  decide +kernel
def t167851 : CertTree := (.conflictDup 2 4 6 8)
theorem t167851_ok : checkTreeNode 12 85 13 [1,0,7,9,10,0,4,12,6,2,3] [] [] t167851 = true := by
  decide +kernel
def t167850 : CertTree := (.conflictDup 2 4 5 7)
theorem t167850_ok : checkTreeNode 12 85 13 [1,0,7,9,10,12,4,0,6,2,3] [] [] t167850 = true := by
  decide +kernel
def t167849 : CertTree := (.conflictDup 1 3 3 5)
theorem t167849_ok : checkTreeNode 12 85 13 [1,12,7,9,10,0,4,0,6,2,3] [] [] t167849 = true := by
  decide +kernel
def t167848 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t167848_ok : checkTreeNode 12 85 13 [1,0,7,9,10,0,4,0,6,2,3] [12] [] t167848 = true := by
  decide +kernel
def t132208 : CertTree := (.branch false t167872 [(1,t167873),(5,t167874),(7,t167875)])
theorem t132208_ok : checkTreeNode 12 85 12 [1,0,10,9,7,0,4,0,6,2,3] [] [] t132208 = true := by
  dsimp only [t132208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167872_ok,t167873_ok,t167874_ok,t167875_ok]
  decide +kernel
def t132207 : CertTree := (.branch false t167868 [(1,t167869),(3,t167870),(7,t167871)])
theorem t132207_ok : checkTreeNode 12 85 12 [1,0,9,0,7,10,4,0,6,2,3] [] [] t132207 = true := by
  dsimp only [t132207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167868_ok,t167869_ok,t167870_ok,t167871_ok]
  decide +kernel
def t132206 : CertTree := (.branch false t167864 [(1,t167865),(5,t167866),(7,t167867)])
theorem t132206_ok : checkTreeNode 12 85 12 [1,0,9,10,7,0,4,0,6,2,3] [] [] t132206 = true := by
  dsimp only [t132206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167864_ok,t167865_ok,t167866_ok,t167867_ok]
  decide +kernel
def t132205 : CertTree := (.branch false t167860 [(1,t167861),(3,t167862),(7,t167863)])
theorem t132205_ok : checkTreeNode 12 85 12 [1,0,7,0,10,9,4,0,6,2,3] [] [] t132205 = true := by
  dsimp only [t132205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167860_ok,t167861_ok,t167862_ok,t167863_ok]
  decide +kernel
def t132204 : CertTree := (.branch false t167856 [(1,t167857),(3,t167858),(7,t167859)])
theorem t132204_ok : checkTreeNode 12 85 12 [1,0,7,0,9,10,4,0,6,2,3] [] [] t132204 = true := by
  dsimp only [t132204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167856_ok,t167857_ok,t167858_ok,t167859_ok]
  decide +kernel
def t132203 : CertTree := (.branch false t167852 [(1,t167853),(5,t167854),(7,t167855)])
theorem t132203_ok : checkTreeNode 12 85 12 [1,0,7,10,9,0,4,0,6,2,3] [] [] t132203 = true := by
  dsimp only [t132203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167852_ok,t167853_ok,t167854_ok,t167855_ok]
  decide +kernel
def t132202 : CertTree := (.branch false t167848 [(1,t167849),(5,t167850),(7,t167851)])
theorem t132202_ok : checkTreeNode 12 85 12 [1,0,7,9,10,0,4,0,6,2,3] [] [] t132202 = true := by
  dsimp only [t132202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167848_ok,t167849_ok,t167850_ok,t167851_ok]
  decide +kernel
def t93886 : CertTree := (.conflictDup 3 5 7 9)
theorem t93886_ok : checkTreeNode 12 85 11 [1,0,0,9,7,0,4,10,6,2,3] [] [] t93886 = true := by
  decide +kernel
def t93885 : CertTree := (.dual 9998 [(833,p 0xb9683884185922082),(2500,p 0x842038a1082),(1667,p 0x18c6)] [])
theorem t93885_ok : checkTreeNode 12 85 11 [1,0,0,9,7,10,4,0,6,2,3] [] [] t93885 = true := by
  decide +kernel
def t93884 : CertTree := (.advance 8 11 t132208)
theorem t93884_ok : checkTreeNode 12 85 11 [1,0,10,9,7,0,4,0,6,2,3] [] [] t93884 = true := by
  dsimp only [t93884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132208_ok]
  decide +kernel
def t93883 : CertTree := (.conflictDup 0 2 8 11)
theorem t93883_ok : checkTreeNode 12 85 11 [1,10,0,9,7,0,4,0,6,2,3] [] [] t93883 = true := by
  decide +kernel
def t93882 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t93882_ok : checkTreeNode 12 85 11 [1,0,0,9,7,0,4,0,6,2,3] [10] [] t93882 = true := by
  decide +kernel
def t93881 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t93881_ok : checkTreeNode 12 85 11 [1,0,9,0,7,0,4,10,6,2,3] [] [] t93881 = true := by
  decide +kernel
def t93880 : CertTree := (.advance 8 11 t132207)
theorem t93880_ok : checkTreeNode 12 85 11 [1,0,9,0,7,10,4,0,6,2,3] [] [] t93880 = true := by
  dsimp only [t93880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132207_ok]
  decide +kernel
def t93879 : CertTree := (.advance 8 11 t132206)
theorem t93879_ok : checkTreeNode 12 85 11 [1,0,9,10,7,0,4,0,6,2,3] [] [] t93879 = true := by
  dsimp only [t93879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132206_ok]
  decide +kernel
def t93878 : CertTree := (.conflictDup 0 2 8 11)
theorem t93878_ok : checkTreeNode 12 85 11 [1,10,9,0,7,0,4,0,6,2,3] [] [] t93878 = true := by
  decide +kernel
def t93877 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t93877_ok : checkTreeNode 12 85 11 [1,0,9,0,7,0,4,0,6,2,3] [10] [] t93877 = true := by
  decide +kernel
def t93876 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t93876_ok : checkTreeNode 12 85 11 [1,0,7,0,0,9,4,10,6,2,3] [] [] t93876 = true := by
  decide +kernel
def t93875 : CertTree := (.advance 8 11 t132205)
theorem t93875_ok : checkTreeNode 12 85 11 [1,0,7,0,10,9,4,0,6,2,3] [] [] t93875 = true := by
  dsimp only [t93875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132205_ok]
  decide +kernel
def t93874 : CertTree := (.dual 9998 [(714,p 0x2e5a0e25061e394814a3122082),(2857,p 0x421014a50a1082),(2143,p 0x294a)] [])
theorem t93874_ok : checkTreeNode 12 85 11 [1,0,7,10,0,9,4,0,6,2,3] [] [] t93874 = true := by
  decide +kernel
def t93873 : CertTree := (.conflictDup 0 2 8 11)
theorem t93873_ok : checkTreeNode 12 85 11 [1,10,7,0,0,9,4,0,6,2,3] [] [] t93873 = true := by
  decide +kernel
def t93872 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t93872_ok : checkTreeNode 12 85 11 [1,0,7,0,0,9,4,0,6,2,3] [10] [] t93872 = true := by
  decide +kernel
def t93871 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t93871_ok : checkTreeNode 12 85 11 [1,0,7,0,9,0,4,10,6,2,3] [] [] t93871 = true := by
  decide +kernel
def t93870 : CertTree := (.advance 8 11 t132204)
theorem t93870_ok : checkTreeNode 12 85 11 [1,0,7,0,9,10,4,0,6,2,3] [] [] t93870 = true := by
  dsimp only [t93870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132204_ok]
  decide +kernel
def t93869 : CertTree := (.advance 8 11 t132203)
theorem t93869_ok : checkTreeNode 12 85 11 [1,0,7,10,9,0,4,0,6,2,3] [] [] t93869 = true := by
  dsimp only [t93869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132203_ok]
  decide +kernel
def t93868 : CertTree := (.conflictDup 0 2 8 11)
theorem t93868_ok : checkTreeNode 12 85 11 [1,10,7,0,9,0,4,0,6,2,3] [] [] t93868 = true := by
  decide +kernel
def t93867 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t93867_ok : checkTreeNode 12 85 11 [1,0,7,0,9,0,4,0,6,2,3] [10] [] t93867 = true := by
  decide +kernel
def t93866 : CertTree := (.conflictDup 2 4 7 9)
theorem t93866_ok : checkTreeNode 12 85 11 [1,0,7,9,0,0,4,10,6,2,3] [] [] t93866 = true := by
  decide +kernel
def t93865 : CertTree := (.dual 9998 [(714,p 0x2e5a0e25061e394814a3122082),(2857,p 0x421014a50a1082),(2143,p 0x294a)] [])
theorem t93865_ok : checkTreeNode 12 85 11 [1,0,7,9,0,10,4,0,6,2,3] [] [] t93865 = true := by
  decide +kernel
def t93864 : CertTree := (.advance 8 11 t132202)
theorem t93864_ok : checkTreeNode 12 85 11 [1,0,7,9,10,0,4,0,6,2,3] [] [] t93864 = true := by
  dsimp only [t93864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132202_ok]
  decide +kernel
def t93863 : CertTree := (.conflictDup 0 2 8 11)
theorem t93863_ok : checkTreeNode 12 85 11 [1,10,7,9,0,0,4,0,6,2,3] [] [] t93863 = true := by
  decide +kernel
def t93862 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t93862_ok : checkTreeNode 12 85 11 [1,0,7,9,0,0,4,0,6,2,3] [10] [] t93862 = true := by
  decide +kernel
def t57143 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t57143_ok : checkTreeNode 12 85 10 [1,0,0,0,7,0,4,9,6,2,3] [] [] t57143 = true := by
  decide +kernel
def t57142 : CertTree := (.dual 10000 [(714,p 0x2e5a0e21061a58e1882),(2857,p 0x21081638a1082),(715,p 0x21081238a1082)] [])
theorem t57142_ok : checkTreeNode 12 85 10 [1,0,0,0,7,9,4,0,6,2,3] [] [] t57142 = true := by
  decide +kernel
def t57141 : CertTree := (.branch false t93882 [(1,t93883),(2,t93884),(5,t93885),(7,t93886)])
theorem t57141_ok : checkTreeNode 12 85 10 [1,0,0,9,7,0,4,0,6,2,3] [] [] t57141 = true := by
  dsimp only [t57141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93882_ok,t93883_ok,t93884_ok,t93885_ok,t93886_ok]
  decide +kernel
def t57140 : CertTree := (.branch false t93877 [(1,t93878),(3,t93879),(5,t93880),(7,t93881)])
theorem t57140_ok : checkTreeNode 12 85 10 [1,0,9,0,7,0,4,0,6,2,3] [] [] t57140 = true := by
  dsimp only [t57140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93877_ok,t93878_ok,t93879_ok,t93880_ok,t93881_ok]
  decide +kernel
def t57139 : CertTree := (.dual 10002 [(556,p 0x5cb41c88e628d2c418820c2),(555,p 0x5cb41c78e628b24318818c2),(556,p 0x421018c61218c6),(3333,p 0x18c61218c6),(556,p 0x63182108)] [])
theorem t57139_ok : checkTreeNode 12 85 10 [1,9,0,0,7,0,4,0,6,2,3] [] [] t57139 = true := by
  decide +kernel
def t57138 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t57138_ok : checkTreeNode 12 85 10 [1,0,0,0,7,0,4,0,6,2,3] [9] [] t57138 = true := by
  decide +kernel
def t57137 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t57137_ok : checkTreeNode 12 85 10 [1,0,7,0,0,0,4,9,6,2,3] [] [] t57137 = true := by
  decide +kernel
def t57136 : CertTree := (.branch false t93872 [(1,t93873),(3,t93874),(4,t93875),(7,t93876)])
theorem t57136_ok : checkTreeNode 12 85 10 [1,0,7,0,0,9,4,0,6,2,3] [] [] t57136 = true := by
  dsimp only [t57136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93872_ok,t93873_ok,t93874_ok,t93875_ok,t93876_ok]
  decide +kernel
def t57135 : CertTree := (.branch false t93867 [(1,t93868),(3,t93869),(5,t93870),(7,t93871)])
theorem t57135_ok : checkTreeNode 12 85 10 [1,0,7,0,9,0,4,0,6,2,3] [] [] t57135 = true := by
  dsimp only [t57135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93867_ok,t93868_ok,t93869_ok,t93870_ok,t93871_ok]
  decide +kernel
def t57134 : CertTree := (.branch false t93862 [(1,t93863),(4,t93864),(5,t93865),(7,t93866)])
theorem t57134_ok : checkTreeNode 12 85 10 [1,0,7,9,0,0,4,0,6,2,3] [] [] t57134 = true := by
  dsimp only [t57134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93862_ok,t93863_ok,t93864_ok,t93865_ok,t93866_ok]
  decide +kernel
def t57133 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t57133_ok : checkTreeNode 12 85 10 [1,9,7,0,0,0,4,0,6,2,3] [] [] t57133 = true := by
  decide +kernel
def t57132 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t57132_ok : checkTreeNode 12 85 10 [1,0,7,0,0,0,4,0,6,2,3] [9] [] t57132 = true := by
  decide +kernel
def t30511 : CertTree := (.branch false t57138 [(1,t57139),(2,t57140),(3,t57141),(5,t57142),(7,t57143)])
theorem t30511_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,4,0,6,2,3] [] [] t30511 = true := by
  dsimp only [t30511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57138_ok,t57139_ok,t57140_ok,t57141_ok,t57142_ok,t57143_ok]
  decide +kernel
def t30510 : CertTree := (.branch false t57132 [(1,t57133),(3,t57134),(4,t57135),(5,t57136),(7,t57137)])
theorem t30510_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,4,0,6,2,3] [] [] t30510 = true := by
  dsimp only [t30510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57132_ok,t57133_ok,t57134_ok,t57135_ok,t57136_ok,t57137_ok]
  decide +kernel
def t15377 : CertTree := (.conflictDup 6 8 8 11)
theorem t15377_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,4,7,6,2,3] [] [] t15377 = true := by
  decide +kernel
def t15376 : CertTree := (.conflictDup 5 7 8 11)
theorem t15376_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,4,0,6,2,3] [] [] t15376 = true := by
  decide +kernel
def t15375 : CertTree := (.advance 8 10 t30511)
theorem t15375_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,4,0,6,2,3] [] [] t15375 = true := by
  dsimp only [t15375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30511_ok]
  decide +kernel
def t15374 : CertTree := (.dual 10 [(1,p 0xb9683913c72905922082),(1,p 0x10840f2c529048a1082),(1,p 0x34529438a1082)] [])
theorem t15374_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,4,0,6,2,3] [] [] t15374 = true := by
  decide +kernel
def t15373 : CertTree := (.advance 8 10 t30510)
theorem t15373_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,4,0,6,2,3] [] [] t15373 = true := by
  dsimp only [t15373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30510_ok]
  decide +kernel
def t15372 : CertTree := (.conflictDup 0 2 8 10)
theorem t15372_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,4,0,6,2,3] [] [] t15372 = true := by
  decide +kernel
def t15371 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t15371_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,4,0,6,2,3] [7] [] t15371 = true := by
  decide +kernel
def t7185 : CertTree := (.dual 48 [(2,p 0x5cb4a0ba689e6962882),(1,p 0x5cb4a09a279a5922082),(2,p 0x5cb4a08a279a4922082),(3,p 0xb4a489e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t7185_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,0,4,0,2,3] [6] [] t7185 = true := by
  decide +kernel
def t7184 : CertTree := (.branch false t15371 [(1,t15372),(2,t15373),(3,t15374),(4,t15375),(5,t15376),(7,t15377)])
theorem t7184_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,0,6,2,3] [] [] t7184 = true := by
  dsimp only [t7184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15371_ok,t15372_ok,t15373_ok,t15374_ok,t15375_ok,t15376_ok,t15377_ok]
  decide +kernel
end Pure12L85
