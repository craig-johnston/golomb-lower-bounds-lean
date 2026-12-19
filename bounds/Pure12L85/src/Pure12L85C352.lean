import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210677 : CertTree := (.conflictDup 2 5 7 10)
theorem t210677_ok : checkTreeNode 12 85 17 [1,12,10,8,7,14,3,16,5,4,2] [] [] t210677 = true := by
  decide +kernel
def t210676 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210676_ok : checkTreeNode 12 85 17 [1,12,10,8,7,14,3,0,5,4,2] [16] [] t210676 = true := by
  decide +kernel
def t209580 : CertTree := (.branch false t210676 [(7,t210677)])
theorem t209580_ok : checkTreeNode 12 85 16 [1,12,10,8,7,14,3,0,5,4,2] [] [] t209580 = true := by
  dsimp only [t209580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210676_ok,t210677_ok]
  decide +kernel
def t209579 : CertTree := (.conflictDup 5 8 8 10)
theorem t209579_ok : checkTreeNode 12 85 16 [1,9,7,13,12,11,3,5,15,4,2] [] [] t209579 = true := by
  decide +kernel
def t209578 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209578_ok : checkTreeNode 12 85 16 [1,9,7,13,12,11,3,5,0,4,2] [15] [] t209578 = true := by
  decide +kernel
def t205895 : CertTree := (.conflictDup 2 5 7 11)
theorem t205895_ok : checkTreeNode 12 85 15 [1,12,10,8,7,0,3,14,5,4,2] [] [] t205895 = true := by
  decide +kernel
def t205894 : CertTree := (.advance 3 5 t209580)
theorem t205894_ok : checkTreeNode 12 85 15 [1,12,10,8,7,14,3,0,5,4,2] [] [] t205894 = true := by
  dsimp only [t205894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209580_ok]
  decide +kernel
def t205893 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205893_ok : checkTreeNode 12 85 15 [1,12,10,8,7,0,3,0,5,4,2] [14] [] t205893 = true := by
  decide +kernel
def t205892 : CertTree := (.conflictDup 2 5 7 11)
theorem t205892_ok : checkTreeNode 12 85 15 [1,12,8,10,7,0,3,14,5,4,2] [] [] t205892 = true := by
  decide +kernel
def t205891 : CertTree := (.conflictDup 3 5 5 7)
theorem t205891_ok : checkTreeNode 12 85 15 [1,12,8,10,7,14,3,0,5,4,2] [] [] t205891 = true := by
  decide +kernel
def t205890 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205890_ok : checkTreeNode 12 85 15 [1,12,8,10,7,0,3,0,5,4,2] [14] [] t205890 = true := by
  decide +kernel
def t205889 : CertTree := (.conflictDup 2 5 7 11)
theorem t205889_ok : checkTreeNode 12 85 15 [1,12,10,7,8,0,3,14,5,4,2] [] [] t205889 = true := by
  decide +kernel
def t205888 : CertTree := (.conflictDup 2 4 5 7)
theorem t205888_ok : checkTreeNode 12 85 15 [1,12,10,7,8,14,3,0,5,4,2] [] [] t205888 = true := by
  decide +kernel
def t205887 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205887_ok : checkTreeNode 12 85 15 [1,12,10,7,8,0,3,0,5,4,2] [14] [] t205887 = true := by
  decide +kernel
def t205886 : CertTree := (.conflictDup 2 5 7 11)
theorem t205886_ok : checkTreeNode 12 85 15 [1,12,8,7,10,0,3,14,5,4,2] [] [] t205886 = true := by
  decide +kernel
def t205885 : CertTree := (.conflictDup 3 5 5 7)
theorem t205885_ok : checkTreeNode 12 85 15 [1,12,8,7,10,14,3,0,5,4,2] [] [] t205885 = true := by
  decide +kernel
def t205884 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205884_ok : checkTreeNode 12 85 15 [1,12,8,7,10,0,3,0,5,4,2] [14] [] t205884 = true := by
  decide +kernel
def t205883 : CertTree := (.conflictDup 2 4 7 9)
theorem t205883_ok : checkTreeNode 12 85 15 [1,0,7,12,8,10,3,14,5,4,2] [] [] t205883 = true := by
  decide +kernel
def t205882 : CertTree := (.conflictDup 1 3 4 7)
theorem t205882_ok : checkTreeNode 12 85 15 [1,14,7,12,8,10,3,0,5,4,2] [] [] t205882 = true := by
  decide +kernel
def t205881 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t205881_ok : checkTreeNode 12 85 15 [1,0,7,12,8,10,3,0,5,4,2] [14] [] t205881 = true := by
  decide +kernel
def t205880 : CertTree := (.conflictDup 2 5 7 11)
theorem t205880_ok : checkTreeNode 12 85 15 [1,12,7,10,8,0,3,14,5,4,2] [] [] t205880 = true := by
  decide +kernel
def t205879 : CertTree := (.conflictDup 2 4 5 7)
theorem t205879_ok : checkTreeNode 12 85 15 [1,12,7,10,8,14,3,0,5,4,2] [] [] t205879 = true := by
  decide +kernel
def t205878 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205878_ok : checkTreeNode 12 85 15 [1,12,7,10,8,0,3,0,5,4,2] [14] [] t205878 = true := by
  decide +kernel
def t205877 : CertTree := (.conflictDup 2 5 7 11)
theorem t205877_ok : checkTreeNode 12 85 15 [1,12,7,8,10,0,3,14,5,4,2] [] [] t205877 = true := by
  decide +kernel
def t205876 : CertTree := (.conflictDup 1 4 4 7)
theorem t205876_ok : checkTreeNode 12 85 15 [1,12,7,8,10,14,3,0,5,4,2] [] [] t205876 = true := by
  decide +kernel
def t205875 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205875_ok : checkTreeNode 12 85 15 [1,12,7,8,10,0,3,0,5,4,2] [14] [] t205875 = true := by
  decide +kernel
def t205874 : CertTree := (.conflictDup 5 8 8 11)
theorem t205874_ok : checkTreeNode 12 85 15 [1,10,7,9,13,12,3,5,14,4,2] [] [] t205874 = true := by
  decide +kernel
def t205873 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t205873_ok : checkTreeNode 12 85 15 [1,10,7,9,13,12,3,5,0,4,2] [14] [] t205873 = true := by
  decide +kernel
def t205872 : CertTree := (.branch false t209578 [(8,t209579)])
theorem t205872_ok : checkTreeNode 12 85 15 [1,9,7,13,12,11,3,5,0,4,2] [] [] t205872 = true := by
  dsimp only [t205872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209578_ok,t209579_ok]
  decide +kernel
def t196067 : CertTree := (.branch false t205893 [(5,t205894),(7,t205895)])
theorem t196067_ok : checkTreeNode 12 85 14 [1,12,10,8,7,0,3,0,5,4,2] [] [] t196067 = true := by
  dsimp only [t196067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205893_ok,t205894_ok,t205895_ok]
  decide +kernel
def t196066 : CertTree := (.conflictDup 4 7 7 10)
theorem t196066_ok : checkTreeNode 12 85 14 [1,0,8,10,7,12,3,13,5,4,2] [] [] t196066 = true := by
  decide +kernel
def t196065 : CertTree := (.conflictDup 0 3 4 7)
theorem t196065_ok : checkTreeNode 12 85 14 [1,13,8,10,7,12,3,0,5,4,2] [] [] t196065 = true := by
  decide +kernel
def t196064 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196064_ok : checkTreeNode 12 85 14 [1,0,8,10,7,12,3,0,5,4,2] [13] [] t196064 = true := by
  decide +kernel
def t196063 : CertTree := (.branch false t205890 [(5,t205891),(7,t205892)])
theorem t196063_ok : checkTreeNode 12 85 14 [1,12,8,10,7,0,3,0,5,4,2] [] [] t196063 = true := by
  dsimp only [t196063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205890_ok,t205891_ok,t205892_ok]
  decide +kernel
def t196062 : CertTree := (.branch false t205887 [(5,t205888),(7,t205889)])
theorem t196062_ok : checkTreeNode 12 85 14 [1,12,10,7,8,0,3,0,5,4,2] [] [] t196062 = true := by
  dsimp only [t196062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205887_ok,t205888_ok,t205889_ok]
  decide +kernel
def t196061 : CertTree := (.branch false t205884 [(5,t205885),(7,t205886)])
theorem t196061_ok : checkTreeNode 12 85 14 [1,12,8,7,10,0,3,0,5,4,2] [] [] t196061 = true := by
  dsimp only [t196061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205884_ok,t205885_ok,t205886_ok]
  decide +kernel
def t196060 : CertTree := (.branch false t205881 [(1,t205882),(7,t205883)])
theorem t196060_ok : checkTreeNode 12 85 14 [1,0,7,12,8,10,3,0,5,4,2] [] [] t196060 = true := by
  dsimp only [t196060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205881_ok,t205882_ok,t205883_ok]
  decide +kernel
def t196059 : CertTree := (.conflictDup 3 5 7 9)
theorem t196059_ok : checkTreeNode 12 85 14 [1,0,7,10,8,12,3,13,5,4,2] [] [] t196059 = true := by
  decide +kernel
def t196058 : CertTree := (.conflictDup 1 3 4 6)
theorem t196058_ok : checkTreeNode 12 85 14 [1,13,7,10,8,12,3,0,5,4,2] [] [] t196058 = true := by
  decide +kernel
def t196057 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196057_ok : checkTreeNode 12 85 14 [1,0,7,10,8,12,3,0,5,4,2] [13] [] t196057 = true := by
  decide +kernel
def t196056 : CertTree := (.branch false t205878 [(5,t205879),(7,t205880)])
theorem t196056_ok : checkTreeNode 12 85 14 [1,12,7,10,8,0,3,0,5,4,2] [] [] t196056 = true := by
  dsimp only [t196056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205878_ok,t205879_ok,t205880_ok]
  decide +kernel
def t196055 : CertTree := (.branch false t205875 [(5,t205876),(7,t205877)])
theorem t196055_ok : checkTreeNode 12 85 14 [1,12,7,8,10,0,3,0,5,4,2] [] [] t196055 = true := by
  dsimp only [t196055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205875_ok,t205876_ok,t205877_ok]
  decide +kernel
def t196054 : CertTree := (.conflictDup 3 5 8 11)
theorem t196054_ok : checkTreeNode 12 85 14 [1,9,11,12,7,0,3,5,13,4,2] [] [] t196054 = true := by
  decide +kernel
def t196053 : CertTree := (.conflictDup 0 3 5 8)
theorem t196053_ok : checkTreeNode 12 85 14 [1,9,11,12,7,13,3,5,0,4,2] [] [] t196053 = true := by
  decide +kernel
def t196052 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196052_ok : checkTreeNode 12 85 14 [1,9,11,12,7,0,3,5,0,4,2] [13] [] t196052 = true := by
  decide +kernel
def t196051 : CertTree := (.conflictDup 3 5 8 11)
theorem t196051_ok : checkTreeNode 12 85 14 [1,9,11,7,12,0,3,5,13,4,2] [] [] t196051 = true := by
  decide +kernel
def t196050 : CertTree := (.conflictDup 0 3 5 8)
theorem t196050_ok : checkTreeNode 12 85 14 [1,9,11,7,12,13,3,5,0,4,2] [] [] t196050 = true := by
  decide +kernel
def t196049 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196049_ok : checkTreeNode 12 85 14 [1,9,11,7,12,0,3,5,0,4,2] [13] [] t196049 = true := by
  decide +kernel
def t196048 : CertTree := (.conflictDup 1 3 8 10)
theorem t196048_ok : checkTreeNode 12 85 14 [1,10,7,0,9,12,3,5,13,4,2] [] [] t196048 = true := by
  decide +kernel
def t196047 : CertTree := (.conflictDup 2 4 5 8)
theorem t196047_ok : checkTreeNode 12 85 14 [1,10,7,13,9,12,3,5,0,4,2] [] [] t196047 = true := by
  decide +kernel
def t196046 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196046_ok : checkTreeNode 12 85 14 [1,10,7,0,9,12,3,5,0,4,2] [13] [] t196046 = true := by
  decide +kernel
def t196045 : CertTree := (.conflictDup 2 4 8 11)
theorem t196045_ok : checkTreeNode 12 85 14 [1,10,7,12,9,0,3,5,13,4,2] [] [] t196045 = true := by
  decide +kernel
def t196044 : CertTree := (.conflictDup 3 5 5 8)
theorem t196044_ok : checkTreeNode 12 85 14 [1,10,7,12,9,13,3,5,0,4,2] [] [] t196044 = true := by
  decide +kernel
def t196043 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196043_ok : checkTreeNode 12 85 14 [1,10,7,12,9,0,3,5,0,4,2] [13] [] t196043 = true := by
  decide +kernel
def t196042 : CertTree := (.conflictDup 1 3 8 10)
theorem t196042_ok : checkTreeNode 12 85 14 [1,10,7,9,0,12,3,5,13,4,2] [] [] t196042 = true := by
  decide +kernel
def t196041 : CertTree := (.branch false t205873 [(8,t205874)])
theorem t196041_ok : checkTreeNode 12 85 14 [1,10,7,9,13,12,3,5,0,4,2] [] [] t196041 = true := by
  dsimp only [t196041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205873_ok,t205874_ok]
  decide +kernel
def t196040 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196040_ok : checkTreeNode 12 85 14 [1,10,7,9,0,12,3,5,0,4,2] [13] [] t196040 = true := by
  decide +kernel
def t196039 : CertTree := (.conflictDup 1 3 8 10)
theorem t196039_ok : checkTreeNode 12 85 14 [1,10,7,9,12,0,3,5,13,4,2] [] [] t196039 = true := by
  decide +kernel
def t196038 : CertTree := (.conflictDup 3 5 5 8)
theorem t196038_ok : checkTreeNode 12 85 14 [1,10,7,9,12,13,3,5,0,4,2] [] [] t196038 = true := by
  decide +kernel
def t196037 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196037_ok : checkTreeNode 12 85 14 [1,10,7,9,12,0,3,5,0,4,2] [13] [] t196037 = true := by
  decide +kernel
def t196036 : CertTree := (.conflictDup 5 8 8 11)
theorem t196036_ok : checkTreeNode 12 85 14 [1,9,7,0,12,11,3,5,13,4,2] [] [] t196036 = true := by
  decide +kernel
def t196035 : CertTree := (.advance 5 7 t205872)
theorem t196035_ok : checkTreeNode 12 85 14 [1,9,7,13,12,11,3,5,0,4,2] [] [] t196035 = true := by
  dsimp only [t196035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205872_ok]
  decide +kernel
def t196034 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196034_ok : checkTreeNode 12 85 14 [1,9,7,0,12,11,3,5,0,4,2] [13] [] t196034 = true := by
  decide +kernel
def t196033 : CertTree := (.conflictDup 0 3 8 10)
theorem t196033_ok : checkTreeNode 12 85 14 [1,9,7,0,11,12,3,5,13,4,2] [] [] t196033 = true := by
  decide +kernel
def t196032 : CertTree := (.conflictDup 2 4 5 8)
theorem t196032_ok : checkTreeNode 12 85 14 [1,9,7,13,11,12,3,5,0,4,2] [] [] t196032 = true := by
  decide +kernel
def t196031 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196031_ok : checkTreeNode 12 85 14 [1,9,7,0,11,12,3,5,0,4,2] [13] [] t196031 = true := by
  decide +kernel
def t196030 : CertTree := (.conflictDup 2 4 8 11)
theorem t196030_ok : checkTreeNode 12 85 14 [1,9,7,12,11,0,3,5,13,4,2] [] [] t196030 = true := by
  decide +kernel
def t196029 : CertTree := (.conflictDup 1 3 5 7)
theorem t196029_ok : checkTreeNode 12 85 14 [1,9,7,12,11,13,3,5,0,4,2] [] [] t196029 = true := by
  decide +kernel
def t196028 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196028_ok : checkTreeNode 12 85 14 [1,9,7,12,11,0,3,5,0,4,2] [13] [] t196028 = true := by
  decide +kernel
def t196027 : CertTree := (.conflictDup 0 3 8 10)
theorem t196027_ok : checkTreeNode 12 85 14 [1,9,7,11,0,12,3,5,13,4,2] [] [] t196027 = true := by
  decide +kernel
def t196026 : CertTree := (.conflictDup 0 4 4 7)
theorem t196026_ok : checkTreeNode 12 85 14 [1,9,7,11,13,12,3,5,0,4,2] [] [] t196026 = true := by
  decide +kernel
def t196025 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196025_ok : checkTreeNode 12 85 14 [1,9,7,11,0,12,3,5,0,4,2] [13] [] t196025 = true := by
  decide +kernel
def t196024 : CertTree := (.conflictDup 0 3 8 10)
theorem t196024_ok : checkTreeNode 12 85 14 [1,9,7,11,12,0,3,5,13,4,2] [] [] t196024 = true := by
  decide +kernel
def t196023 : CertTree := (.conflictDup 1 3 5 7)
theorem t196023_ok : checkTreeNode 12 85 14 [1,9,7,11,12,13,3,5,0,4,2] [] [] t196023 = true := by
  decide +kernel
def t196022 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196022_ok : checkTreeNode 12 85 14 [1,9,7,11,12,0,3,5,0,4,2] [13] [] t196022 = true := by
  decide +kernel
def t175727 : CertTree := (.conflictDup 3 5 6 8)
theorem t175727_ok : checkTreeNode 12 85 13 [1,0,10,8,7,0,3,12,5,4,2] [] [] t175727 = true := by
  decide +kernel
def t175726 : CertTree := (.conflictDup 3 5 5 7)
theorem t175726_ok : checkTreeNode 12 85 13 [1,0,10,8,7,12,3,0,5,4,2] [] [] t175726 = true := by
  decide +kernel
def t175725 : CertTree := (.advance 0 2 t196067)
theorem t175725_ok : checkTreeNode 12 85 13 [1,12,10,8,7,0,3,0,5,4,2] [] [] t175725 = true := by
  dsimp only [t175725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196067_ok]
  decide +kernel
def t175724 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175724_ok : checkTreeNode 12 85 13 [1,0,10,8,7,0,3,0,5,4,2] [12] [] t175724 = true := by
  decide +kernel
def t175723 : CertTree := (.conflictDup 4 6 7 9)
theorem t175723_ok : checkTreeNode 12 85 13 [1,0,8,0,7,10,3,12,5,4,2] [] [] t175723 = true := by
  decide +kernel
def t175722 : CertTree := (.conflictDup 2 4 4 7)
theorem t175722_ok : checkTreeNode 12 85 13 [1,0,8,12,7,10,3,0,5,4,2] [] [] t175722 = true := by
  decide +kernel
def t175721 : CertTree := (.conflictDup 0 2 5 7)
theorem t175721_ok : checkTreeNode 12 85 13 [1,12,8,0,7,10,3,0,5,4,2] [] [] t175721 = true := by
  decide +kernel
def t175720 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t175720_ok : checkTreeNode 12 85 13 [1,0,8,0,7,10,3,0,5,4,2] [12] [] t175720 = true := by
  decide +kernel
def t175719 : CertTree := (.conflictDup 3 5 7 9)
theorem t175719_ok : checkTreeNode 12 85 13 [1,0,8,10,7,0,3,12,5,4,2] [] [] t175719 = true := by
  decide +kernel
def t175718 : CertTree := (.branch false t196064 [(1,t196065),(7,t196066)])
theorem t175718_ok : checkTreeNode 12 85 13 [1,0,8,10,7,12,3,0,5,4,2] [] [] t175718 = true := by
  dsimp only [t175718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196064_ok,t196065_ok,t196066_ok]
  decide +kernel
def t175717 : CertTree := (.advance 0 2 t196063)
theorem t175717_ok : checkTreeNode 12 85 13 [1,12,8,10,7,0,3,0,5,4,2] [] [] t175717 = true := by
  dsimp only [t175717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196063_ok]
  decide +kernel
def t175716 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175716_ok : checkTreeNode 12 85 13 [1,0,8,10,7,0,3,0,5,4,2] [12] [] t175716 = true := by
  decide +kernel
def t175715 : CertTree := (.conflictDup 2 4 7 9)
theorem t175715_ok : checkTreeNode 12 85 13 [1,0,10,7,8,0,3,12,5,4,2] [] [] t175715 = true := by
  decide +kernel
def t175714 : CertTree := (.conflictDup 3 5 5 7)
theorem t175714_ok : checkTreeNode 12 85 13 [1,0,10,7,8,12,3,0,5,4,2] [] [] t175714 = true := by
  decide +kernel
def t175713 : CertTree := (.advance 0 2 t196062)
theorem t175713_ok : checkTreeNode 12 85 13 [1,12,10,7,8,0,3,0,5,4,2] [] [] t175713 = true := by
  dsimp only [t175713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196062_ok]
  decide +kernel
def t175712 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175712_ok : checkTreeNode 12 85 13 [1,0,10,7,8,0,3,0,5,4,2] [12] [] t175712 = true := by
  decide +kernel
def t175711 : CertTree := (.conflictDup 3 5 7 9)
theorem t175711_ok : checkTreeNode 12 85 13 [1,0,8,7,10,0,3,12,5,4,2] [] [] t175711 = true := by
  decide +kernel
def t175710 : CertTree := (.conflictDup 2 4 5 7)
theorem t175710_ok : checkTreeNode 12 85 13 [1,0,8,7,10,12,3,0,5,4,2] [] [] t175710 = true := by
  decide +kernel
def t175709 : CertTree := (.advance 0 2 t196061)
theorem t175709_ok : checkTreeNode 12 85 13 [1,12,8,7,10,0,3,0,5,4,2] [] [] t175709 = true := by
  dsimp only [t175709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196061_ok]
  decide +kernel
def t175708 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175708_ok : checkTreeNode 12 85 13 [1,0,8,7,10,0,3,0,5,4,2] [12] [] t175708 = true := by
  decide +kernel
def t175707 : CertTree := (.conflictDup 4 7 7 10)
theorem t175707_ok : checkTreeNode 12 85 13 [1,0,7,0,8,10,3,12,5,4,2] [] [] t175707 = true := by
  decide +kernel
def t175706 : CertTree := (.advance 5 7 t196060)
theorem t175706_ok : checkTreeNode 12 85 13 [1,0,7,12,8,10,3,0,5,4,2] [] [] t175706 = true := by
  dsimp only [t175706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196060_ok]
  decide +kernel
def t175705 : CertTree := (.conflictDup 0 2 5 7)
theorem t175705_ok : checkTreeNode 12 85 13 [1,12,7,0,8,10,3,0,5,4,2] [] [] t175705 = true := by
  decide +kernel
def t175704 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t175704_ok : checkTreeNode 12 85 13 [1,0,7,0,8,10,3,0,5,4,2] [12] [] t175704 = true := by
  decide +kernel
def t175703 : CertTree := (.conflictDup 2 4 7 9)
theorem t175703_ok : checkTreeNode 12 85 13 [1,0,7,10,8,0,3,12,5,4,2] [] [] t175703 = true := by
  decide +kernel
def t175702 : CertTree := (.branch false t196057 [(1,t196058),(7,t196059)])
theorem t175702_ok : checkTreeNode 12 85 13 [1,0,7,10,8,12,3,0,5,4,2] [] [] t175702 = true := by
  dsimp only [t175702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196057_ok,t196058_ok,t196059_ok]
  decide +kernel
def t175701 : CertTree := (.advance 0 2 t196056)
theorem t175701_ok : checkTreeNode 12 85 13 [1,12,7,10,8,0,3,0,5,4,2] [] [] t175701 = true := by
  dsimp only [t175701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196056_ok]
  decide +kernel
def t175700 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175700_ok : checkTreeNode 12 85 13 [1,0,7,10,8,0,3,0,5,4,2] [12] [] t175700 = true := by
  decide +kernel
def t175699 : CertTree := (.conflictDup 2 4 6 8)
theorem t175699_ok : checkTreeNode 12 85 13 [1,0,7,8,10,0,3,12,5,4,2] [] [] t175699 = true := by
  decide +kernel
def t175698 : CertTree := (.conflictDup 2 4 5 7)
theorem t175698_ok : checkTreeNode 12 85 13 [1,0,7,8,10,12,3,0,5,4,2] [] [] t175698 = true := by
  decide +kernel
def t175697 : CertTree := (.advance 0 2 t196055)
theorem t175697_ok : checkTreeNode 12 85 13 [1,12,7,8,10,0,3,0,5,4,2] [] [] t175697 = true := by
  dsimp only [t175697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196055_ok]
  decide +kernel
def t175696 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175696_ok : checkTreeNode 12 85 13 [1,0,7,8,10,0,3,0,5,4,2] [12] [] t175696 = true := by
  decide +kernel
def t175695 : CertTree := (.conflictDup 0 3 6 9)
theorem t175695_ok : checkTreeNode 12 85 13 [1,10,9,0,7,0,3,5,12,4,2] [] [] t175695 = true := by
  decide +kernel
def t175694 : CertTree := (.conflictDup 0 3 5 8)
theorem t175694_ok : checkTreeNode 12 85 13 [1,10,9,0,7,12,3,5,0,4,2] [] [] t175694 = true := by
  decide +kernel
def t175693 : CertTree := (.conflictDup 1 3 3 5)
theorem t175693_ok : checkTreeNode 12 85 13 [1,10,9,12,7,0,3,5,0,4,2] [] [] t175693 = true := by
  decide +kernel
def t175692 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175692_ok : checkTreeNode 12 85 13 [1,10,9,0,7,0,3,5,0,4,2] [12] [] t175692 = true := by
  decide +kernel
def t175691 : CertTree := (.conflictDup 0 3 7 10)
theorem t175691_ok : checkTreeNode 12 85 13 [1,9,11,0,7,0,3,5,12,4,2] [] [] t175691 = true := by
  decide +kernel
def t175690 : CertTree := (.conflictDup 1 3 5 8)
theorem t175690_ok : checkTreeNode 12 85 13 [1,9,11,0,7,12,3,5,0,4,2] [] [] t175690 = true := by
  decide +kernel
def t175689 : CertTree := (.branch false t196052 [(5,t196053),(8,t196054)])
theorem t175689_ok : checkTreeNode 12 85 13 [1,9,11,12,7,0,3,5,0,4,2] [] [] t175689 = true := by
  dsimp only [t175689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196052_ok,t196053_ok,t196054_ok]
  decide +kernel
def t175688 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175688_ok : checkTreeNode 12 85 13 [1,9,11,0,7,0,3,5,0,4,2] [12] [] t175688 = true := by
  decide +kernel
def t175687 : CertTree := (.conflictDup 2 4 8 10)
theorem t175687_ok : checkTreeNode 12 85 13 [1,10,9,7,0,0,3,5,12,4,2] [] [] t175687 = true := by
  decide +kernel
def t175686 : CertTree := (.conflictDup 0 3 5 8)
theorem t175686_ok : checkTreeNode 12 85 13 [1,10,9,7,0,12,3,5,0,4,2] [] [] t175686 = true := by
  decide +kernel
def t175685 : CertTree := (.conflictDup 1 3 3 5)
theorem t175685_ok : checkTreeNode 12 85 13 [1,10,9,7,12,0,3,5,0,4,2] [] [] t175685 = true := by
  decide +kernel
def t175684 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175684_ok : checkTreeNode 12 85 13 [1,10,9,7,0,0,3,5,0,4,2] [12] [] t175684 = true := by
  decide +kernel
def t175683 : CertTree := (.conflictDup 2 4 8 11)
theorem t175683_ok : checkTreeNode 12 85 13 [1,9,11,7,0,0,3,5,12,4,2] [] [] t175683 = true := by
  decide +kernel
def t175682 : CertTree := (.conflictDup 1 3 5 8)
theorem t175682_ok : checkTreeNode 12 85 13 [1,9,11,7,0,12,3,5,0,4,2] [] [] t175682 = true := by
  decide +kernel
def t175681 : CertTree := (.branch false t196049 [(5,t196050),(8,t196051)])
theorem t175681_ok : checkTreeNode 12 85 13 [1,9,11,7,12,0,3,5,0,4,2] [] [] t175681 = true := by
  dsimp only [t175681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196049_ok,t196050_ok,t196051_ok]
  decide +kernel
def t175680 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175680_ok : checkTreeNode 12 85 13 [1,9,11,7,0,0,3,5,0,4,2] [12] [] t175680 = true := by
  decide +kernel
def t175679 : CertTree := (.conflictDup 0 3 8 11)
theorem t175679_ok : checkTreeNode 12 85 13 [1,10,7,0,9,0,3,5,12,4,2] [] [] t175679 = true := by
  decide +kernel
def t175678 : CertTree := (.branch false t196046 [(3,t196047),(8,t196048)])
theorem t175678_ok : checkTreeNode 12 85 13 [1,10,7,0,9,12,3,5,0,4,2] [] [] t175678 = true := by
  dsimp only [t175678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196046_ok,t196047_ok,t196048_ok]
  decide +kernel
def t175677 : CertTree := (.branch false t196043 [(5,t196044),(8,t196045)])
theorem t175677_ok : checkTreeNode 12 85 13 [1,10,7,12,9,0,3,5,0,4,2] [] [] t175677 = true := by
  dsimp only [t175677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196043_ok,t196044_ok,t196045_ok]
  decide +kernel
def t175676 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175676_ok : checkTreeNode 12 85 13 [1,10,7,0,9,0,3,5,0,4,2] [12] [] t175676 = true := by
  decide +kernel
def t175675 : CertTree := (.conflictDup 0 3 8 11)
theorem t175675_ok : checkTreeNode 12 85 13 [1,10,7,9,0,0,3,5,12,4,2] [] [] t175675 = true := by
  decide +kernel
def t175674 : CertTree := (.branch false t196040 [(4,t196041),(8,t196042)])
theorem t175674_ok : checkTreeNode 12 85 13 [1,10,7,9,0,12,3,5,0,4,2] [] [] t175674 = true := by
  dsimp only [t175674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196040_ok,t196041_ok,t196042_ok]
  decide +kernel
def t175673 : CertTree := (.branch false t196037 [(5,t196038),(8,t196039)])
theorem t175673_ok : checkTreeNode 12 85 13 [1,10,7,9,12,0,3,5,0,4,2] [] [] t175673 = true := by
  dsimp only [t175673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196037_ok,t196038_ok,t196039_ok]
  decide +kernel
def t175672 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175672_ok : checkTreeNode 12 85 13 [1,10,7,9,0,0,3,5,0,4,2] [12] [] t175672 = true := by
  decide +kernel
def t175671 : CertTree := (.conflictDup 1 3 8 10)
theorem t175671_ok : checkTreeNode 12 85 13 [1,9,7,0,0,11,3,5,12,4,2] [] [] t175671 = true := by
  decide +kernel
def t175670 : CertTree := (.branch false t196034 [(3,t196035),(8,t196036)])
theorem t175670_ok : checkTreeNode 12 85 13 [1,9,7,0,12,11,3,5,0,4,2] [] [] t175670 = true := by
  dsimp only [t175670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196034_ok,t196035_ok,t196036_ok]
  decide +kernel
def t175669 : CertTree := (.conflictDup 2 4 5 8)
theorem t175669_ok : checkTreeNode 12 85 13 [1,9,7,12,0,11,3,5,0,4,2] [] [] t175669 = true := by
  decide +kernel
def t175668 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t175668_ok : checkTreeNode 12 85 13 [1,9,7,0,0,11,3,5,0,4,2] [12] [] t175668 = true := by
  decide +kernel
def t175667 : CertTree := (.conflictDup 1 3 8 10)
theorem t175667_ok : checkTreeNode 12 85 13 [1,9,7,0,11,0,3,5,12,4,2] [] [] t175667 = true := by
  decide +kernel
def t175666 : CertTree := (.branch false t196031 [(3,t196032),(8,t196033)])
theorem t175666_ok : checkTreeNode 12 85 13 [1,9,7,0,11,12,3,5,0,4,2] [] [] t175666 = true := by
  dsimp only [t175666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196031_ok,t196032_ok,t196033_ok]
  decide +kernel
def t175665 : CertTree := (.branch false t196028 [(5,t196029),(8,t196030)])
theorem t175665_ok : checkTreeNode 12 85 13 [1,9,7,12,11,0,3,5,0,4,2] [] [] t175665 = true := by
  dsimp only [t175665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196028_ok,t196029_ok,t196030_ok]
  decide +kernel
def t175664 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175664_ok : checkTreeNode 12 85 13 [1,9,7,0,11,0,3,5,0,4,2] [12] [] t175664 = true := by
  decide +kernel
def t175663 : CertTree := (.conflictDup 2 4 8 11)
theorem t175663_ok : checkTreeNode 12 85 13 [1,9,7,11,0,0,3,5,12,4,2] [] [] t175663 = true := by
  decide +kernel
def t175662 : CertTree := (.branch false t196025 [(4,t196026),(8,t196027)])
theorem t175662_ok : checkTreeNode 12 85 13 [1,9,7,11,0,12,3,5,0,4,2] [] [] t175662 = true := by
  dsimp only [t175662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196025_ok,t196026_ok,t196027_ok]
  decide +kernel
def t175661 : CertTree := (.branch false t196022 [(5,t196023),(8,t196024)])
theorem t175661_ok : checkTreeNode 12 85 13 [1,9,7,11,12,0,3,5,0,4,2] [] [] t175661 = true := by
  dsimp only [t175661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196022_ok,t196023_ok,t196024_ok]
  decide +kernel
def t175660 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175660_ok : checkTreeNode 12 85 13 [1,9,7,11,0,0,3,5,0,4,2] [12] [] t175660 = true := by
  decide +kernel
def t142032 : CertTree := (.branch false t175724 [(1,t175725),(5,t175726),(7,t175727)])
theorem t142032_ok : checkTreeNode 12 85 12 [1,0,10,8,7,0,3,0,5,4,2] [] [] t142032 = true := by
  dsimp only [t142032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175724_ok,t175725_ok,t175726_ok,t175727_ok]
  decide +kernel
def t142031 : CertTree := (.branch false t175720 [(1,t175721),(3,t175722),(7,t175723)])
theorem t142031_ok : checkTreeNode 12 85 12 [1,0,8,0,7,10,3,0,5,4,2] [] [] t142031 = true := by
  dsimp only [t142031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175720_ok,t175721_ok,t175722_ok,t175723_ok]
  decide +kernel
def t142030 : CertTree := (.branch false t175716 [(1,t175717),(5,t175718),(7,t175719)])
theorem t142030_ok : checkTreeNode 12 85 12 [1,0,8,10,7,0,3,0,5,4,2] [] [] t142030 = true := by
  dsimp only [t142030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175716_ok,t175717_ok,t175718_ok,t175719_ok]
  decide +kernel
def t142029 : CertTree := (.branch false t175712 [(1,t175713),(5,t175714),(7,t175715)])
theorem t142029_ok : checkTreeNode 12 85 12 [1,0,10,7,8,0,3,0,5,4,2] [] [] t142029 = true := by
  dsimp only [t142029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175712_ok,t175713_ok,t175714_ok,t175715_ok]
  decide +kernel
def t142028 : CertTree := (.branch false t175708 [(1,t175709),(5,t175710),(7,t175711)])
theorem t142028_ok : checkTreeNode 12 85 12 [1,0,8,7,10,0,3,0,5,4,2] [] [] t142028 = true := by
  dsimp only [t142028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175708_ok,t175709_ok,t175710_ok,t175711_ok]
  decide +kernel
def t142027 : CertTree := (.branch false t175704 [(1,t175705),(3,t175706),(7,t175707)])
theorem t142027_ok : checkTreeNode 12 85 12 [1,0,7,0,8,10,3,0,5,4,2] [] [] t142027 = true := by
  dsimp only [t142027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175704_ok,t175705_ok,t175706_ok,t175707_ok]
  decide +kernel
def t142026 : CertTree := (.branch false t175700 [(1,t175701),(5,t175702),(7,t175703)])
theorem t142026_ok : checkTreeNode 12 85 12 [1,0,7,10,8,0,3,0,5,4,2] [] [] t142026 = true := by
  dsimp only [t142026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175700_ok,t175701_ok,t175702_ok,t175703_ok]
  decide +kernel
def t142025 : CertTree := (.branch false t175696 [(1,t175697),(5,t175698),(7,t175699)])
theorem t142025_ok : checkTreeNode 12 85 12 [1,0,7,8,10,0,3,0,5,4,2] [] [] t142025 = true := by
  dsimp only [t142025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175696_ok,t175697_ok,t175698_ok,t175699_ok]
  decide +kernel
def t142024 : CertTree := (.branch false t175692 [(3,t175693),(5,t175694),(8,t175695)])
theorem t142024_ok : checkTreeNode 12 85 12 [1,10,9,0,7,0,3,5,0,4,2] [] [] t142024 = true := by
  dsimp only [t142024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175692_ok,t175693_ok,t175694_ok,t175695_ok]
  decide +kernel
def t142023 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t142023_ok : checkTreeNode 12 85 12 [1,9,0,0,7,0,3,5,11,4,2] [] [] t142023 = true := by
  decide +kernel
def t142022 : CertTree := (.dual 10 [(1,p 0x2e5a502d2712930f2c418820c2),(2,p 0x1218c6)] [])
theorem t142022_ok : checkTreeNode 12 85 12 [1,9,0,0,7,11,3,5,0,4,2] [] [] t142022 = true := by
  decide +kernel
def t142021 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c418820c2),(1,p 0x631818c6)] [])
theorem t142021_ok : checkTreeNode 12 85 12 [1,9,0,11,7,0,3,5,0,4,2] [] [] t142021 = true := by
  decide +kernel
def t142020 : CertTree := (.branch false t175688 [(3,t175689),(5,t175690),(8,t175691)])
theorem t142020_ok : checkTreeNode 12 85 12 [1,9,11,0,7,0,3,5,0,4,2] [] [] t142020 = true := by
  dsimp only [t142020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175688_ok,t175689_ok,t175690_ok,t175691_ok]
  decide +kernel
def t142019 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t142019_ok : checkTreeNode 12 85 12 [1,9,0,0,7,0,3,5,0,4,2] [11] [] t142019 = true := by
  decide +kernel
def t142018 : CertTree := (.branch false t175684 [(4,t175685),(5,t175686),(8,t175687)])
theorem t142018_ok : checkTreeNode 12 85 12 [1,10,9,7,0,0,3,5,0,4,2] [] [] t142018 = true := by
  dsimp only [t142018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175684_ok,t175685_ok,t175686_ok,t175687_ok]
  decide +kernel
def t142017 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t142017_ok : checkTreeNode 12 85 12 [1,9,0,7,0,0,3,5,11,4,2] [] [] t142017 = true := by
  decide +kernel
def t142016 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25262239482c418820c2),(2,p 0x529418c6)] [])
theorem t142016_ok : checkTreeNode 12 85 12 [1,9,0,7,0,11,3,5,0,4,2] [] [] t142016 = true := by
  decide +kernel
def t142015 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c418820c2),(1,p 0x631818c6)] [])
theorem t142015_ok : checkTreeNode 12 85 12 [1,9,0,7,11,0,3,5,0,4,2] [] [] t142015 = true := by
  decide +kernel
def t142014 : CertTree := (.branch false t175680 [(4,t175681),(5,t175682),(8,t175683)])
theorem t142014_ok : checkTreeNode 12 85 12 [1,9,11,7,0,0,3,5,0,4,2] [] [] t142014 = true := by
  dsimp only [t142014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175680_ok,t175681_ok,t175682_ok,t175683_ok]
  decide +kernel
def t142013 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t142013_ok : checkTreeNode 12 85 12 [1,9,0,7,0,0,3,5,0,4,2] [11] [] t142013 = true := by
  decide +kernel
def t142012 : CertTree := (.conflictDup 4 7 7 11)
theorem t142012_ok : checkTreeNode 12 85 12 [1,0,7,0,9,10,3,5,11,4,2] [] [] t142012 = true := by
  decide +kernel
def t142011 : CertTree := (.conflictDup 2 4 5 8)
theorem t142011_ok : checkTreeNode 12 85 12 [1,0,7,11,9,10,3,5,0,4,2] [] [] t142011 = true := by
  decide +kernel
def t142010 : CertTree := (.conflictDup 1 3 5 8)
theorem t142010_ok : checkTreeNode 12 85 12 [1,11,7,0,9,10,3,5,0,4,2] [] [] t142010 = true := by
  decide +kernel
def t142009 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t142009_ok : checkTreeNode 12 85 12 [1,0,7,0,9,10,3,5,0,4,2] [11] [] t142009 = true := by
  decide +kernel
def t142008 : CertTree := (.conflictDup 2 4 8 11)
theorem t142008_ok : checkTreeNode 12 85 12 [1,0,7,10,9,0,3,5,11,4,2] [] [] t142008 = true := by
  decide +kernel
def t142007 : CertTree := (.conflictDup 3 5 5 8)
theorem t142007_ok : checkTreeNode 12 85 12 [1,0,7,10,9,11,3,5,0,4,2] [] [] t142007 = true := by
  decide +kernel
def t142006 : CertTree := (.conflictDup 0 3 3 5)
theorem t142006_ok : checkTreeNode 12 85 12 [1,11,7,10,9,0,3,5,0,4,2] [] [] t142006 = true := by
  decide +kernel
def t142005 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142005_ok : checkTreeNode 12 85 12 [1,0,7,10,9,0,3,5,0,4,2] [11] [] t142005 = true := by
  decide +kernel
def t142004 : CertTree := (.branch false t175676 [(3,t175677),(5,t175678),(8,t175679)])
theorem t142004_ok : checkTreeNode 12 85 12 [1,10,7,0,9,0,3,5,0,4,2] [] [] t142004 = true := by
  dsimp only [t142004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175676_ok,t175677_ok,t175678_ok,t175679_ok]
  decide +kernel
def t142003 : CertTree := (.conflictDup 2 4 7 9)
theorem t142003_ok : checkTreeNode 12 85 12 [1,0,7,9,0,10,3,5,11,4,2] [] [] t142003 = true := by
  decide +kernel
def t142002 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t142002_ok : checkTreeNode 12 85 12 [1,0,7,9,11,10,3,5,0,4,2] [] [] t142002 = true := by
  decide +kernel
def t142001 : CertTree := (.conflictDup 1 3 5 8)
theorem t142001_ok : checkTreeNode 12 85 12 [1,11,7,9,0,10,3,5,0,4,2] [] [] t142001 = true := by
  decide +kernel
def t142000 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142000_ok : checkTreeNode 12 85 12 [1,0,7,9,0,10,3,5,0,4,2] [11] [] t142000 = true := by
  decide +kernel
def t141999 : CertTree := (.conflictDup 2 4 7 9)
theorem t141999_ok : checkTreeNode 12 85 12 [1,0,7,9,10,0,3,5,11,4,2] [] [] t141999 = true := by
  decide +kernel
def t141998 : CertTree := (.conflictDup 3 5 5 8)
theorem t141998_ok : checkTreeNode 12 85 12 [1,0,7,9,10,11,3,5,0,4,2] [] [] t141998 = true := by
  decide +kernel
def t141997 : CertTree := (.conflictDup 0 3 3 5)
theorem t141997_ok : checkTreeNode 12 85 12 [1,11,7,9,10,0,3,5,0,4,2] [] [] t141997 = true := by
  decide +kernel
def t141996 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t141996_ok : checkTreeNode 12 85 12 [1,0,7,9,10,0,3,5,0,4,2] [11] [] t141996 = true := by
  decide +kernel
def t141995 : CertTree := (.branch false t175672 [(4,t175673),(5,t175674),(8,t175675)])
theorem t141995_ok : checkTreeNode 12 85 12 [1,10,7,9,0,0,3,5,0,4,2] [] [] t141995 = true := by
  dsimp only [t141995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175672_ok,t175673_ok,t175674_ok,t175675_ok]
  decide +kernel
def t141994 : CertTree := (.conflictDup 0 3 8 11)
theorem t141994_ok : checkTreeNode 12 85 12 [1,9,7,0,0,0,3,5,11,4,2] [] [] t141994 = true := by
  decide +kernel
def t141993 : CertTree := (.branch false t175668 [(3,t175669),(4,t175670),(8,t175671)])
theorem t141993_ok : checkTreeNode 12 85 12 [1,9,7,0,0,11,3,5,0,4,2] [] [] t141993 = true := by
  dsimp only [t141993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175668_ok,t175669_ok,t175670_ok,t175671_ok]
  decide +kernel
def t141992 : CertTree := (.branch false t175664 [(3,t175665),(5,t175666),(8,t175667)])
theorem t141992_ok : checkTreeNode 12 85 12 [1,9,7,0,11,0,3,5,0,4,2] [] [] t141992 = true := by
  dsimp only [t141992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175664_ok,t175665_ok,t175666_ok,t175667_ok]
  decide +kernel
def t141991 : CertTree := (.branch false t175660 [(4,t175661),(5,t175662),(8,t175663)])
theorem t141991_ok : checkTreeNode 12 85 12 [1,9,7,11,0,0,3,5,0,4,2] [] [] t141991 = true := by
  dsimp only [t141991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175660_ok,t175661_ok,t175662_ok,t175663_ok]
  decide +kernel
def t141990 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t141990_ok : checkTreeNode 12 85 12 [1,9,7,0,0,0,3,5,0,4,2] [11] [] t141990 = true := by
  decide +kernel
def t103098 : CertTree := (.conflictDup 3 5 7 9)
theorem t103098_ok : checkTreeNode 12 85 11 [1,0,0,8,7,0,3,10,5,4,2] [] [] t103098 = true := by
  decide +kernel
def t103097 : CertTree := (.dual 10 [(1,p 0xb9683894186922082),(2,p 0x38a1082)] [])
theorem t103097_ok : checkTreeNode 12 85 11 [1,0,0,8,7,10,3,0,5,4,2] [] [] t103097 = true := by
  decide +kernel
def t103096 : CertTree := (.advance 8 11 t142032)
theorem t103096_ok : checkTreeNode 12 85 11 [1,0,10,8,7,0,3,0,5,4,2] [] [] t103096 = true := by
  dsimp only [t103096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142032_ok]
  decide +kernel
def t103095 : CertTree := (.conflictDup 0 2 8 11)
theorem t103095_ok : checkTreeNode 12 85 11 [1,10,0,8,7,0,3,0,5,4,2] [] [] t103095 = true := by
  decide +kernel
def t103094 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t103094_ok : checkTreeNode 12 85 11 [1,0,0,8,7,0,3,0,5,4,2] [10] [] t103094 = true := by
  decide +kernel
def t103093 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103093_ok : checkTreeNode 12 85 11 [1,0,8,0,7,0,3,10,5,4,2] [] [] t103093 = true := by
  decide +kernel
def t103092 : CertTree := (.advance 8 11 t142031)
theorem t103092_ok : checkTreeNode 12 85 11 [1,0,8,0,7,10,3,0,5,4,2] [] [] t103092 = true := by
  dsimp only [t103092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142031_ok]
  decide +kernel
def t103091 : CertTree := (.advance 8 11 t142030)
theorem t103091_ok : checkTreeNode 12 85 11 [1,0,8,10,7,0,3,0,5,4,2] [] [] t103091 = true := by
  dsimp only [t103091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142030_ok]
  decide +kernel
def t103090 : CertTree := (.conflictDup 0 2 8 11)
theorem t103090_ok : checkTreeNode 12 85 11 [1,10,8,0,7,0,3,0,5,4,2] [] [] t103090 = true := by
  decide +kernel
def t103089 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t103089_ok : checkTreeNode 12 85 11 [1,0,8,0,7,0,3,0,5,4,2] [10] [] t103089 = true := by
  decide +kernel
def t103088 : CertTree := (.conflictDup 3 5 7 9)
theorem t103088_ok : checkTreeNode 12 85 11 [1,0,0,7,8,0,3,10,5,4,2] [] [] t103088 = true := by
  decide +kernel
def t103087 : CertTree := (.dual 10 [(1,p 0xb9683894186922082),(2,p 0x38a1082)] [])
theorem t103087_ok : checkTreeNode 12 85 11 [1,0,0,7,8,10,3,0,5,4,2] [] [] t103087 = true := by
  decide +kernel
def t103086 : CertTree := (.advance 8 11 t142029)
theorem t103086_ok : checkTreeNode 12 85 11 [1,0,10,7,8,0,3,0,5,4,2] [] [] t103086 = true := by
  dsimp only [t103086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142029_ok]
  decide +kernel
def t103085 : CertTree := (.conflictDup 0 2 8 11)
theorem t103085_ok : checkTreeNode 12 85 11 [1,10,0,7,8,0,3,0,5,4,2] [] [] t103085 = true := by
  decide +kernel
def t103084 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t103084_ok : checkTreeNode 12 85 11 [1,0,0,7,8,0,3,0,5,4,2] [10] [] t103084 = true := by
  decide +kernel
def t103083 : CertTree := (.conflictDup 2 4 7 9)
theorem t103083_ok : checkTreeNode 12 85 11 [1,0,8,7,0,0,3,10,5,4,2] [] [] t103083 = true := by
  decide +kernel
def t103082 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e394818a3122082),(2,p 0x14a50a1082)] [])
theorem t103082_ok : checkTreeNode 12 85 11 [1,0,8,7,0,10,3,0,5,4,2] [] [] t103082 = true := by
  decide +kernel
def t103081 : CertTree := (.advance 8 11 t142028)
theorem t103081_ok : checkTreeNode 12 85 11 [1,0,8,7,10,0,3,0,5,4,2] [] [] t103081 = true := by
  dsimp only [t103081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142028_ok]
  decide +kernel
def t103080 : CertTree := (.conflictDup 0 2 8 11)
theorem t103080_ok : checkTreeNode 12 85 11 [1,10,8,7,0,0,3,0,5,4,2] [] [] t103080 = true := by
  decide +kernel
def t103079 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t103079_ok : checkTreeNode 12 85 11 [1,0,8,7,0,0,3,0,5,4,2] [10] [] t103079 = true := by
  decide +kernel
def t103078 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103078_ok : checkTreeNode 12 85 11 [1,0,7,0,8,0,3,10,5,4,2] [] [] t103078 = true := by
  decide +kernel
def t103077 : CertTree := (.advance 8 11 t142027)
theorem t103077_ok : checkTreeNode 12 85 11 [1,0,7,0,8,10,3,0,5,4,2] [] [] t103077 = true := by
  dsimp only [t103077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142027_ok]
  decide +kernel
def t103076 : CertTree := (.advance 8 11 t142026)
theorem t103076_ok : checkTreeNode 12 85 11 [1,0,7,10,8,0,3,0,5,4,2] [] [] t103076 = true := by
  dsimp only [t103076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142026_ok]
  decide +kernel
def t103075 : CertTree := (.conflictDup 0 2 8 11)
theorem t103075_ok : checkTreeNode 12 85 11 [1,10,7,0,8,0,3,0,5,4,2] [] [] t103075 = true := by
  decide +kernel
def t103074 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t103074_ok : checkTreeNode 12 85 11 [1,0,7,0,8,0,3,0,5,4,2] [10] [] t103074 = true := by
  decide +kernel
def t103073 : CertTree := (.conflictDup 2 4 7 9)
theorem t103073_ok : checkTreeNode 12 85 11 [1,0,7,8,0,0,3,10,5,4,2] [] [] t103073 = true := by
  decide +kernel
def t103072 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e394818a3122082),(2,p 0x14a50a1082)] [])
theorem t103072_ok : checkTreeNode 12 85 11 [1,0,7,8,0,10,3,0,5,4,2] [] [] t103072 = true := by
  decide +kernel
def t103071 : CertTree := (.advance 8 11 t142025)
theorem t103071_ok : checkTreeNode 12 85 11 [1,0,7,8,10,0,3,0,5,4,2] [] [] t103071 = true := by
  dsimp only [t103071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142025_ok]
  decide +kernel
def t103070 : CertTree := (.conflictDup 0 2 8 11)
theorem t103070_ok : checkTreeNode 12 85 11 [1,10,7,8,0,0,3,0,5,4,2] [] [] t103070 = true := by
  decide +kernel
def t103069 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t103069_ok : checkTreeNode 12 85 11 [1,0,7,8,0,0,3,0,5,4,2] [10] [] t103069 = true := by
  decide +kernel
def t103068 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103068_ok : checkTreeNode 12 85 11 [1,0,9,0,7,0,3,5,10,4,2] [] [] t103068 = true := by
  decide +kernel
def t103067 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t103067_ok : checkTreeNode 12 85 11 [1,0,9,0,7,10,3,5,0,4,2] [] [] t103067 = true := by
  decide +kernel
def t103066 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t103066_ok : checkTreeNode 12 85 11 [1,0,9,10,7,0,3,5,0,4,2] [] [] t103066 = true := by
  decide +kernel
def t103065 : CertTree := (.advance 0 2 t142024)
theorem t103065_ok : checkTreeNode 12 85 11 [1,10,9,0,7,0,3,5,0,4,2] [] [] t103065 = true := by
  dsimp only [t103065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142024_ok]
  decide +kernel
def t103064 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103064_ok : checkTreeNode 12 85 11 [1,0,9,0,7,0,3,5,0,4,2] [10] [] t103064 = true := by
  decide +kernel
def t103063 : CertTree := (.branch false t142019 [(2,t142020),(3,t142021),(5,t142022),(8,t142023)])
theorem t103063_ok : checkTreeNode 12 85 11 [1,9,0,0,7,0,3,5,0,4,2] [] [] t103063 = true := by
  dsimp only [t103063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142019_ok,t142020_ok,t142021_ok,t142022_ok,t142023_ok]
  decide +kernel
def t103062 : CertTree := (.conflictDup 2 4 8 11)
theorem t103062_ok : checkTreeNode 12 85 11 [1,0,9,7,0,0,3,5,10,4,2] [] [] t103062 = true := by
  decide +kernel
def t103061 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e252622394814a3122082),(2,p 0x14a50a1082)] [])
theorem t103061_ok : checkTreeNode 12 85 11 [1,0,9,7,0,10,3,5,0,4,2] [] [] t103061 = true := by
  decide +kernel
def t103060 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t103060_ok : checkTreeNode 12 85 11 [1,0,9,7,10,0,3,5,0,4,2] [] [] t103060 = true := by
  decide +kernel
def t103059 : CertTree := (.advance 0 2 t142018)
theorem t103059_ok : checkTreeNode 12 85 11 [1,10,9,7,0,0,3,5,0,4,2] [] [] t103059 = true := by
  dsimp only [t103059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142018_ok]
  decide +kernel
def t103058 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103058_ok : checkTreeNode 12 85 11 [1,0,9,7,0,0,3,5,0,4,2] [10] [] t103058 = true := by
  decide +kernel
def t103057 : CertTree := (.branch false t142013 [(2,t142014),(4,t142015),(5,t142016),(8,t142017)])
theorem t103057_ok : checkTreeNode 12 85 11 [1,9,0,7,0,0,3,5,0,4,2] [] [] t103057 = true := by
  dsimp only [t103057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142013_ok,t142014_ok,t142015_ok,t142016_ok,t142017_ok]
  decide +kernel
def t103056 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103056_ok : checkTreeNode 12 85 11 [1,0,7,0,9,0,3,5,10,4,2] [] [] t103056 = true := by
  decide +kernel
def t103055 : CertTree := (.branch false t142009 [(1,t142010),(3,t142011),(8,t142012)])
theorem t103055_ok : checkTreeNode 12 85 11 [1,0,7,0,9,10,3,5,0,4,2] [] [] t103055 = true := by
  dsimp only [t103055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142009_ok,t142010_ok,t142011_ok,t142012_ok]
  decide +kernel
def t103054 : CertTree := (.branch false t142005 [(1,t142006),(5,t142007),(8,t142008)])
theorem t103054_ok : checkTreeNode 12 85 11 [1,0,7,10,9,0,3,5,0,4,2] [] [] t103054 = true := by
  dsimp only [t103054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142005_ok,t142006_ok,t142007_ok,t142008_ok]
  decide +kernel
def t103053 : CertTree := (.advance 0 2 t142004)
theorem t103053_ok : checkTreeNode 12 85 11 [1,10,7,0,9,0,3,5,0,4,2] [] [] t103053 = true := by
  dsimp only [t103053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142004_ok]
  decide +kernel
def t103052 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103052_ok : checkTreeNode 12 85 11 [1,0,7,0,9,0,3,5,0,4,2] [10] [] t103052 = true := by
  decide +kernel
def t103051 : CertTree := (.conflictDup 2 4 8 11)
theorem t103051_ok : checkTreeNode 12 85 11 [1,0,7,9,0,0,3,5,10,4,2] [] [] t103051 = true := by
  decide +kernel
def t103050 : CertTree := (.branch false t142000 [(1,t142001),(4,t142002),(8,t142003)])
theorem t103050_ok : checkTreeNode 12 85 11 [1,0,7,9,0,10,3,5,0,4,2] [] [] t103050 = true := by
  dsimp only [t103050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142000_ok,t142001_ok,t142002_ok,t142003_ok]
  decide +kernel
def t103049 : CertTree := (.branch false t141996 [(1,t141997),(5,t141998),(8,t141999)])
theorem t103049_ok : checkTreeNode 12 85 11 [1,0,7,9,10,0,3,5,0,4,2] [] [] t103049 = true := by
  dsimp only [t103049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141996_ok,t141997_ok,t141998_ok,t141999_ok]
  decide +kernel
def t103048 : CertTree := (.advance 0 2 t141995)
theorem t103048_ok : checkTreeNode 12 85 11 [1,10,7,9,0,0,3,5,0,4,2] [] [] t103048 = true := by
  dsimp only [t103048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141995_ok]
  decide +kernel
def t103047 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103047_ok : checkTreeNode 12 85 11 [1,0,7,9,0,0,3,5,0,4,2] [10] [] t103047 = true := by
  decide +kernel
def t103046 : CertTree := (.branch false t141990 [(3,t141991),(4,t141992),(5,t141993),(8,t141994)])
theorem t103046_ok : checkTreeNode 12 85 11 [1,9,7,0,0,0,3,5,0,4,2] [] [] t103046 = true := by
  dsimp only [t103046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141990_ok,t141991_ok,t141992_ok,t141993_ok,t141994_ok]
  decide +kernel
def t65132 : CertTree := (.branch false t103094 [(1,t103095),(2,t103096),(5,t103097),(7,t103098)])
theorem t65132_ok : checkTreeNode 12 85 10 [1,0,0,8,7,0,3,0,5,4,2] [] [] t65132 = true := by
  dsimp only [t65132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103094_ok,t103095_ok,t103096_ok,t103097_ok,t103098_ok]
  decide +kernel
def t65131 : CertTree := (.branch false t103089 [(1,t103090),(3,t103091),(5,t103092),(7,t103093)])
theorem t65131_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,3,0,5,4,2] [] [] t65131 = true := by
  dsimp only [t65131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103089_ok,t103090_ok,t103091_ok,t103092_ok,t103093_ok]
  decide +kernel
def t65130 : CertTree := (.branch false t103084 [(1,t103085),(2,t103086),(5,t103087),(7,t103088)])
theorem t65130_ok : checkTreeNode 12 85 10 [1,0,0,7,8,0,3,0,5,4,2] [] [] t65130 = true := by
  dsimp only [t65130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103084_ok,t103085_ok,t103086_ok,t103087_ok,t103088_ok]
  decide +kernel
def t65129 : CertTree := (.branch false t103079 [(1,t103080),(4,t103081),(5,t103082),(7,t103083)])
theorem t65129_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,3,0,5,4,2] [] [] t65129 = true := by
  dsimp only [t65129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103079_ok,t103080_ok,t103081_ok,t103082_ok,t103083_ok]
  decide +kernel
def t65128 : CertTree := (.branch false t103074 [(1,t103075),(3,t103076),(5,t103077),(7,t103078)])
theorem t65128_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,3,0,5,4,2] [] [] t65128 = true := by
  dsimp only [t65128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103074_ok,t103075_ok,t103076_ok,t103077_ok,t103078_ok]
  decide +kernel
def t65127 : CertTree := (.branch false t103069 [(1,t103070),(4,t103071),(5,t103072),(7,t103073)])
theorem t65127_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,3,0,5,4,2] [] [] t65127 = true := by
  dsimp only [t65127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103069_ok,t103070_ok,t103071_ok,t103072_ok,t103073_ok]
  decide +kernel
def t65126 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t65126_ok : checkTreeNode 12 85 10 [1,0,0,0,7,0,3,5,9,4,2] [] [] t65126 = true := by
  decide +kernel
def t65125 : CertTree := (.dual 9999 [(597,p 0xb96940b49c5a4c2d252289a3082),(149,p 0x2e5a5025271a38e1882),(1194,p 0x38a1082)] [])
theorem t65125_ok : checkTreeNode 12 85 10 [1,0,0,0,7,9,3,5,0,4,2] [] [] t65125 = true := by
  decide +kernel
def t65124 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882)] [])
theorem t65124_ok : checkTreeNode 12 85 10 [1,0,0,9,7,0,3,5,0,4,2] [] [] t65124 = true := by
  decide +kernel
def t65123 : CertTree := (.branch false t103064 [(1,t103065),(3,t103066),(5,t103067),(8,t103068)])
theorem t65123_ok : checkTreeNode 12 85 10 [1,0,9,0,7,0,3,5,0,4,2] [] [] t65123 = true := by
  dsimp only [t65123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103064_ok,t103065_ok,t103066_ok,t103067_ok,t103068_ok]
  decide +kernel
def t65122 : CertTree := (.advance 0 2 t103063)
theorem t65122_ok : checkTreeNode 12 85 10 [1,9,0,0,7,0,3,5,0,4,2] [] [] t65122 = true := by
  dsimp only [t65122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103063_ok]
  decide +kernel
def t65121 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t65121_ok : checkTreeNode 12 85 10 [1,0,0,0,7,0,3,5,0,4,2] [9] [] t65121 = true := by
  decide +kernel
def t65120 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t65120_ok : checkTreeNode 12 85 10 [1,0,0,7,0,0,3,5,9,4,2] [] [] t65120 = true := by
  decide +kernel
def t65119 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829079a3082),(625,p 0xb96940b49c5a4c4482907922082),(1667,p 0x38a1082)] [])
theorem t65119_ok : checkTreeNode 12 85 10 [1,0,0,7,0,9,3,5,0,4,2] [] [] t65119 = true := by
  decide +kernel
def t65118 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882)] [])
theorem t65118_ok : checkTreeNode 12 85 10 [1,0,0,7,9,0,3,5,0,4,2] [] [] t65118 = true := by
  decide +kernel
def t65117 : CertTree := (.branch false t103058 [(1,t103059),(4,t103060),(5,t103061),(8,t103062)])
theorem t65117_ok : checkTreeNode 12 85 10 [1,0,9,7,0,0,3,5,0,4,2] [] [] t65117 = true := by
  dsimp only [t65117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103058_ok,t103059_ok,t103060_ok,t103061_ok,t103062_ok]
  decide +kernel
def t65116 : CertTree := (.advance 0 2 t103057)
theorem t65116_ok : checkTreeNode 12 85 10 [1,9,0,7,0,0,3,5,0,4,2] [] [] t65116 = true := by
  dsimp only [t65116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103057_ok]
  decide +kernel
def t65115 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t65115_ok : checkTreeNode 12 85 10 [1,0,0,7,0,0,3,5,0,4,2] [9] [] t65115 = true := by
  decide +kernel
def t65114 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t65114_ok : checkTreeNode 12 85 10 [1,0,7,0,0,0,3,5,9,4,2] [] [] t65114 = true := by
  decide +kernel
def t65113 : CertTree := (.dual 9998 [(238,p 0xb96940b49c5a4c4511c83162882),(714,p 0xb96940b49c4a4c44d1483122082),(1905,p 0xb10840a1082)] [])
theorem t65113_ok : checkTreeNode 12 85 10 [1,0,7,0,0,9,3,5,0,4,2] [] [] t65113 = true := by
  decide +kernel
def t65112 : CertTree := (.branch false t103052 [(1,t103053),(3,t103054),(5,t103055),(8,t103056)])
theorem t65112_ok : checkTreeNode 12 85 10 [1,0,7,0,9,0,3,5,0,4,2] [] [] t65112 = true := by
  dsimp only [t65112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103052_ok,t103053_ok,t103054_ok,t103055_ok,t103056_ok]
  decide +kernel
def t65111 : CertTree := (.branch false t103047 [(1,t103048),(4,t103049),(5,t103050),(8,t103051)])
theorem t65111_ok : checkTreeNode 12 85 10 [1,0,7,9,0,0,3,5,0,4,2] [] [] t65111 = true := by
  dsimp only [t65111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103047_ok,t103048_ok,t103049_ok,t103050_ok,t103051_ok]
  decide +kernel
def t65110 : CertTree := (.advance 0 2 t103046)
theorem t65110_ok : checkTreeNode 12 85 10 [1,9,7,0,0,0,3,5,0,4,2] [] [] t65110 = true := by
  dsimp only [t65110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103046_ok]
  decide +kernel
def t65109 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t65109_ok : checkTreeNode 12 85 10 [1,0,7,0,0,0,3,5,0,4,2] [9] [] t65109 = true := by
  decide +kernel
def t34889 : CertTree := (.conflictDup 6 8 8 11)
theorem t34889_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,3,8,5,4,2] [] [] t34889 = true := by
  decide +kernel
def t34888 : CertTree := (.conflictDup 5 7 8 11)
theorem t34888_ok : checkTreeNode 12 85 9 [1,0,0,0,7,8,3,0,5,4,2] [] [] t34888 = true := by
  decide +kernel
def t34887 : CertTree := (.advance 8 10 t65132)
theorem t34887_ok : checkTreeNode 12 85 9 [1,0,0,8,7,0,3,0,5,4,2] [] [] t34887 = true := by
  dsimp only [t34887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65132_ok]
  decide +kernel
def t34886 : CertTree := (.advance 8 10 t65131)
theorem t34886_ok : checkTreeNode 12 85 9 [1,0,8,0,7,0,3,0,5,4,2] [] [] t34886 = true := by
  dsimp only [t34886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65131_ok]
  decide +kernel
def t34885 : CertTree := (.conflictDup 0 2 8 10)
theorem t34885_ok : checkTreeNode 12 85 9 [1,8,0,0,7,0,3,0,5,4,2] [] [] t34885 = true := by
  decide +kernel
def t34884 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34884_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,3,0,5,4,2] [8] [] t34884 = true := by
  decide +kernel
def t34883 : CertTree := (.conflictDup 6 8 8 11)
theorem t34883_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,3,8,5,4,2] [] [] t34883 = true := by
  decide +kernel
def t34882 : CertTree := (.conflictDup 5 7 8 11)
theorem t34882_ok : checkTreeNode 12 85 9 [1,0,0,7,0,8,3,0,5,4,2] [] [] t34882 = true := by
  decide +kernel
def t34881 : CertTree := (.advance 8 10 t65130)
theorem t34881_ok : checkTreeNode 12 85 9 [1,0,0,7,8,0,3,0,5,4,2] [] [] t34881 = true := by
  dsimp only [t34881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65130_ok]
  decide +kernel
def t34880 : CertTree := (.advance 8 10 t65129)
theorem t34880_ok : checkTreeNode 12 85 9 [1,0,8,7,0,0,3,0,5,4,2] [] [] t34880 = true := by
  dsimp only [t34880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65129_ok]
  decide +kernel
def t34879 : CertTree := (.conflictDup 0 2 8 10)
theorem t34879_ok : checkTreeNode 12 85 9 [1,8,0,7,0,0,3,0,5,4,2] [] [] t34879 = true := by
  decide +kernel
def t34878 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34878_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,3,0,5,4,2] [8] [] t34878 = true := by
  decide +kernel
def t34877 : CertTree := (.conflictDup 6 8 8 11)
theorem t34877_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,3,8,5,4,2] [] [] t34877 = true := by
  decide +kernel
def t34876 : CertTree := (.conflictDup 5 7 8 11)
theorem t34876_ok : checkTreeNode 12 85 9 [1,0,7,0,0,8,3,0,5,4,2] [] [] t34876 = true := by
  decide +kernel
def t34875 : CertTree := (.advance 8 10 t65128)
theorem t34875_ok : checkTreeNode 12 85 9 [1,0,7,0,8,0,3,0,5,4,2] [] [] t34875 = true := by
  dsimp only [t34875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65128_ok]
  decide +kernel
def t34874 : CertTree := (.advance 8 10 t65127)
theorem t34874_ok : checkTreeNode 12 85 9 [1,0,7,8,0,0,3,0,5,4,2] [] [] t34874 = true := by
  dsimp only [t34874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65127_ok]
  decide +kernel
def t34873 : CertTree := (.conflictDup 0 2 8 10)
theorem t34873_ok : checkTreeNode 12 85 9 [1,8,7,0,0,0,3,0,5,4,2] [] [] t34873 = true := by
  decide +kernel
def t34872 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t34872_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,3,0,5,4,2] [8] [] t34872 = true := by
  decide +kernel
def t34871 : CertTree := (.branch false t65121 [(1,t65122),(2,t65123),(3,t65124),(5,t65125),(8,t65126)])
theorem t34871_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,3,5,0,4,2] [] [] t34871 = true := by
  dsimp only [t34871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65121_ok,t65122_ok,t65123_ok,t65124_ok,t65125_ok,t65126_ok]
  decide +kernel
def t34870 : CertTree := (.branch false t65115 [(1,t65116),(2,t65117),(4,t65118),(5,t65119),(8,t65120)])
theorem t34870_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,3,5,0,4,2] [] [] t34870 = true := by
  dsimp only [t34870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65115_ok,t65116_ok,t65117_ok,t65118_ok,t65119_ok,t65120_ok]
  decide +kernel
def t34869 : CertTree := (.branch false t65109 [(1,t65110),(3,t65111),(4,t65112),(5,t65113),(8,t65114)])
theorem t34869_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,3,5,0,4,2] [] [] t34869 = true := by
  dsimp only [t34869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65109_ok,t65110_ok,t65111_ok,t65112_ok,t65113_ok,t65114_ok]
  decide +kernel
def t17655 : CertTree := (.dual 48 [(2,p 0x2689e6962882),(1,p 0x2279a5922082),(2,p 0x2279a4922082),(3,p 0x1e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t17655_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,3,7,5,4,2] [] [] t17655 = true := by
  decide +kernel
def t17654 : CertTree := (.dual 9998 [(833,p 0xb96838b41879e6922082),(834,p 0x69238a1082),(1666,p 0x59238a1082)] [])
theorem t17654_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,3,0,5,4,2] [] [] t17654 = true := by
  decide +kernel
def t17653 : CertTree := (.branch false t34884 [(1,t34885),(2,t34886),(3,t34887),(5,t34888),(7,t34889)])
theorem t17653_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,3,0,5,4,2] [] [] t17653 = true := by
  dsimp only [t17653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34884_ok,t34885_ok,t34886_ok,t34887_ok,t34888_ok,t34889_ok]
  decide +kernel
def t17652 : CertTree := (.branch false t34878 [(1,t34879),(2,t34880),(4,t34881),(5,t34882),(7,t34883)])
theorem t17652_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,3,0,5,4,2] [] [] t17652 = true := by
  dsimp only [t17652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34878_ok,t34879_ok,t34880_ok,t34881_ok,t34882_ok,t34883_ok]
  decide +kernel
def t17651 : CertTree := (.branch false t34872 [(1,t34873),(3,t34874),(4,t34875),(5,t34876),(7,t34877)])
theorem t17651_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,3,0,5,4,2] [] [] t17651 = true := by
  dsimp only [t17651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34872_ok,t34873_ok,t34874_ok,t34875_ok,t34876_ok,t34877_ok]
  decide +kernel
def t17650 : CertTree := (.dual 10002 [(526,p 0xb9683933cd24418820c2),(527,p 0xb9483913cb24318818c2),(526,p 0x21081e59218c6),(1053,p 0x1e59218c6),(526,p 0x1a59218c6),(2631,p 0x59218c6),(527,p 0x162108)] [])
theorem t17650_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,3,0,5,4,2] [] [] t17650 = true := by
  decide +kernel
def t17649 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t17649_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,3,0,5,4,2] [7] [] t17649 = true := by
  decide +kernel
def t17648 : CertTree := (.dual 48 [(2,p 0x2689e6962882),(1,p 0x2279a5922082),(2,p 0x2279a4922082),(3,p 0x1e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t17648_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,3,5,7,4,2] [] [] t17648 = true := by
  decide +kernel
def t17647 : CertTree := (.dual 10000 [(455,p 0x172d2816938a49889e6922082),(454,p 0x172d2816938a49889e5922082),(2273,p 0x59238a1082)] [])
theorem t17647_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,3,5,0,4,2] [] [] t17647 = true := by
  decide +kernel
def t17646 : CertTree := (.advance 6 8 t34871)
theorem t17646_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,3,5,0,4,2] [] [] t17646 = true := by
  dsimp only [t17646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34871_ok]
  decide +kernel
def t17645 : CertTree := (.advance 6 8 t34870)
theorem t17645_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,3,5,0,4,2] [] [] t17645 = true := by
  dsimp only [t17645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34870_ok]
  decide +kernel
def t17644 : CertTree := (.advance 6 8 t34869)
theorem t17644_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,3,5,0,4,2] [] [] t17644 = true := by
  dsimp only [t17644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34869_ok]
  decide +kernel
def t17643 : CertTree := (.conflictDup 0 2 6 8)
theorem t17643_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,3,5,0,4,2] [] [] t17643 = true := by
  decide +kernel
def t17642 : CertTree := (.dual 48 [(2,p 0x2e5a502d272689e6962882),(1,p 0x2e5a5025272279a5922082),(2,p 0x172d282279a4922082),(3,p 0x2d291e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t17642_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,3,5,0,4,2] [7] [] t17642 = true := by
  decide +kernel
def t8236 : CertTree := (.branch false t17649 [(1,t17650),(2,t17651),(3,t17652),(4,t17653),(5,t17654),(7,t17655)])
theorem t8236_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,3,0,5,4,2] [] [] t8236 = true := by
  dsimp only [t8236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17649_ok,t17650_ok,t17651_ok,t17652_ok,t17653_ok,t17654_ok,t17655_ok]
  decide +kernel
def t8235 : CertTree := (.branch false t17642 [(1,t17643),(2,t17644),(3,t17645),(4,t17646),(5,t17647),(8,t17648)])
theorem t8235_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,3,5,0,4,2] [] [] t8235 = true := by
  dsimp only [t8235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17642_ok,t17643_ok,t17644_ok,t17645_ok,t17646_ok,t17647_ok,t17648_ok]
  decide +kernel
def t3125 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f1883162882),(1,p 0xbae5a504d13cd1483122082),(2,p 0xbae5a504513cd1083122082),(3,p 0xb9694913cd14840e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t3125_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,3,0,0,2] [5] [] t3125 = true := by
  decide +kernel
def t3123 : CertTree := (.advance 9 11 t8236)
theorem t3123_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,0,5,4,2] [] [] t3123 = true := by
  dsimp only [t3123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8236_ok]
  decide +kernel
def t3122 : CertTree := (.advance 9 11 t8235)
theorem t3122_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,5,0,4,2] [] [] t3122 = true := by
  dsimp only [t3122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8235_ok]
  decide +kernel
end Pure12L85
