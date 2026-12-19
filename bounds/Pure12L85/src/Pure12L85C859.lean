import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211089 : CertTree := (.conflictDup 1 4 7 11)
theorem t211089_ok : checkTreeNode 12 85 18 [1,15,6,8,11,9,4,17,7,3,2] [] [] t211089 = true := by
  decide +kernel
def t211088 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211088_ok : checkTreeNode 12 85 18 [1,15,6,8,11,9,4,0,7,3,2] [17] [] t211088 = true := by
  decide +kernel
def t211087 : CertTree := (.conflictDup 2 4 8 10)
theorem t211087_ok : checkTreeNode 12 85 18 [1,9,6,14,13,8,4,7,17,3,2] [] [] t211087 = true := by
  decide +kernel
def t211086 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211086_ok : checkTreeNode 12 85 18 [1,9,6,14,13,8,4,7,0,3,2] [17] [] t211086 = true := by
  decide +kernel
def t210786 : CertTree := (.branch false t211088 [(7,t211089)])
theorem t210786_ok : checkTreeNode 12 85 17 [1,15,6,8,11,9,4,0,7,3,2] [] [] t210786 = true := by
  dsimp only [t210786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211088_ok,t211089_ok]
  decide +kernel
def t210785 : CertTree := (.branch false t211086 [(8,t211087)])
theorem t210785_ok : checkTreeNode 12 85 17 [1,9,6,14,13,8,4,7,0,3,2] [] [] t210785 = true := by
  dsimp only [t210785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211086_ok,t211087_ok]
  decide +kernel
def t209893 : CertTree := (.conflictDup 2 5 7 10)
theorem t209893_ok : checkTreeNode 12 85 16 [1,0,6,8,11,9,4,15,7,3,2] [] [] t209893 = true := by
  decide +kernel
def t209892 : CertTree := (.advance 0 2 t210786)
theorem t209892_ok : checkTreeNode 12 85 16 [1,15,6,8,11,9,4,0,7,3,2] [] [] t209892 = true := by
  dsimp only [t209892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210786_ok]
  decide +kernel
def t209891 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t209891_ok : checkTreeNode 12 85 16 [1,0,6,8,11,9,4,0,7,3,2] [15] [] t209891 = true := by
  decide +kernel
def t209890 : CertTree := (.advance 0 3 t210785)
theorem t209890_ok : checkTreeNode 12 85 16 [1,9,6,14,13,8,4,7,0,3,2] [] [] t209890 = true := by
  dsimp only [t209890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210785_ok]
  decide +kernel
def t206879 : CertTree := (.branch false t209891 [(1,t209892),(7,t209893)])
theorem t206879_ok : checkTreeNode 12 85 15 [1,0,6,8,11,9,4,0,7,3,2] [] [] t206879 = true := by
  dsimp only [t206879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209891_ok,t209892_ok,t209893_ok]
  decide +kernel
def t206878 : CertTree := (.conflictDup 5 8 8 11)
theorem t206878_ok : checkTreeNode 12 85 15 [1,9,6,0,13,8,4,7,14,3,2] [] [] t206878 = true := by
  decide +kernel
def t206877 : CertTree := (.advance 1 3 t209890)
theorem t206877_ok : checkTreeNode 12 85 15 [1,9,6,14,13,8,4,7,0,3,2] [] [] t206877 = true := by
  dsimp only [t206877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209890_ok]
  decide +kernel
def t206876 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206876_ok : checkTreeNode 12 85 15 [1,9,6,0,13,8,4,7,0,3,2] [14] [] t206876 = true := by
  decide +kernel
def t206875 : CertTree := (.conflictDup 5 7 8 10)
theorem t206875_ok : checkTreeNode 12 85 15 [1,9,6,12,8,13,4,7,14,3,2] [] [] t206875 = true := by
  decide +kernel
def t206874 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206874_ok : checkTreeNode 12 85 15 [1,9,6,12,8,13,4,7,0,3,2] [14] [] t206874 = true := by
  decide +kernel
def t206873 : CertTree := (.conflictDup 5 8 8 11)
theorem t206873_ok : checkTreeNode 12 85 15 [1,9,6,0,13,7,4,8,14,3,2] [] [] t206873 = true := by
  decide +kernel
def t206872 : CertTree := (.conflictDup 2 4 4 6)
theorem t206872_ok : checkTreeNode 12 85 15 [1,9,6,14,13,7,4,8,0,3,2] [] [] t206872 = true := by
  decide +kernel
def t206871 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206871_ok : checkTreeNode 12 85 15 [1,9,6,0,13,7,4,8,0,3,2] [14] [] t206871 = true := by
  decide +kernel
def t206870 : CertTree := (.conflictDup 1 4 7 11)
theorem t206870_ok : checkTreeNode 12 85 15 [1,9,6,12,7,0,4,14,8,3,2] [] [] t206870 = true := by
  decide +kernel
def t206869 : CertTree := (.conflictDup 2 4 5 7)
theorem t206869_ok : checkTreeNode 12 85 15 [1,9,6,12,7,14,4,0,8,3,2] [] [] t206869 = true := by
  decide +kernel
def t206868 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206868_ok : checkTreeNode 12 85 15 [1,9,6,12,7,0,4,0,8,3,2] [14] [] t206868 = true := by
  decide +kernel
def t206867 : CertTree := (.conflictDup 4 7 8 11)
theorem t206867_ok : checkTreeNode 12 85 15 [1,10,6,0,7,8,4,9,14,3,2] [] [] t206867 = true := by
  decide +kernel
def t206866 : CertTree := (.conflictDup 3 5 5 8)
theorem t206866_ok : checkTreeNode 12 85 15 [1,10,6,14,7,8,4,9,0,3,2] [] [] t206866 = true := by
  decide +kernel
def t206865 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206865_ok : checkTreeNode 12 85 15 [1,10,6,0,7,8,4,9,0,3,2] [14] [] t206865 = true := by
  decide +kernel
def t198064 : CertTree := (.advance 2 4 t206879)
theorem t198064_ok : checkTreeNode 12 85 14 [1,0,6,8,11,9,4,0,7,3,2] [] [] t198064 = true := by
  dsimp only [t198064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206879_ok]
  decide +kernel
def t198063 : CertTree := (.conflictDup 2 5 7 10)
theorem t198063_ok : checkTreeNode 12 85 14 [1,0,6,8,9,11,4,13,7,3,2] [] [] t198063 = true := by
  decide +kernel
def t198062 : CertTree := (.conflictDup 0 3 4 6)
theorem t198062_ok : checkTreeNode 12 85 14 [1,13,6,8,9,11,4,0,7,3,2] [] [] t198062 = true := by
  decide +kernel
def t198061 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198061_ok : checkTreeNode 12 85 14 [1,0,6,8,9,11,4,0,7,3,2] [13] [] t198061 = true := by
  decide +kernel
def t198060 : CertTree := (.conflictDup 0 3 8 10)
theorem t198060_ok : checkTreeNode 12 85 14 [1,9,6,0,0,8,4,7,13,3,2] [] [] t198060 = true := by
  decide +kernel
def t198059 : CertTree := (.branch false t206876 [(3,t206877),(8,t206878)])
theorem t198059_ok : checkTreeNode 12 85 14 [1,9,6,0,13,8,4,7,0,3,2] [] [] t198059 = true := by
  dsimp only [t198059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206876_ok,t206877_ok,t206878_ok]
  decide +kernel
def t198058 : CertTree := (.conflictDup 2 4 5 8)
theorem t198058_ok : checkTreeNode 12 85 14 [1,9,6,13,0,8,4,7,0,3,2] [] [] t198058 = true := by
  decide +kernel
def t198057 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t198057_ok : checkTreeNode 12 85 14 [1,9,6,0,0,8,4,7,0,3,2] [13] [] t198057 = true := by
  decide +kernel
def t198056 : CertTree := (.conflictDup 2 4 8 11)
theorem t198056_ok : checkTreeNode 12 85 14 [1,9,6,12,8,0,4,7,13,3,2] [] [] t198056 = true := by
  decide +kernel
def t198055 : CertTree := (.branch false t206874 [(8,t206875)])
theorem t198055_ok : checkTreeNode 12 85 14 [1,9,6,12,8,13,4,7,0,3,2] [] [] t198055 = true := by
  dsimp only [t198055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206874_ok,t206875_ok]
  decide +kernel
def t198054 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198054_ok : checkTreeNode 12 85 14 [1,9,6,12,8,0,4,7,0,3,2] [13] [] t198054 = true := by
  decide +kernel
def t198053 : CertTree := (.conflictDup 0 3 8 10)
theorem t198053_ok : checkTreeNode 12 85 14 [1,9,6,8,12,0,4,7,13,3,2] [] [] t198053 = true := by
  decide +kernel
def t198052 : CertTree := (.conflictDup 0 4 5 8)
theorem t198052_ok : checkTreeNode 12 85 14 [1,9,6,8,12,13,4,7,0,3,2] [] [] t198052 = true := by
  decide +kernel
def t198051 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198051_ok : checkTreeNode 12 85 14 [1,9,6,8,12,0,4,7,0,3,2] [13] [] t198051 = true := by
  decide +kernel
def t198050 : CertTree := (.conflictDup 5 7 8 10)
theorem t198050_ok : checkTreeNode 12 85 14 [1,8,6,0,10,12,4,7,13,3,2] [] [] t198050 = true := by
  decide +kernel
def t198049 : CertTree := (.conflictDup 3 5 5 8)
theorem t198049_ok : checkTreeNode 12 85 14 [1,8,6,13,10,12,4,7,0,3,2] [] [] t198049 = true := by
  decide +kernel
def t198048 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198048_ok : checkTreeNode 12 85 14 [1,8,6,0,10,12,4,7,0,3,2] [13] [] t198048 = true := by
  decide +kernel
def t198047 : CertTree := (.conflictDup 2 4 8 11)
theorem t198047_ok : checkTreeNode 12 85 14 [1,8,6,12,10,0,4,7,13,3,2] [] [] t198047 = true := by
  decide +kernel
def t198046 : CertTree := (.conflictDup 0 4 4 7)
theorem t198046_ok : checkTreeNode 12 85 14 [1,8,6,12,10,13,4,7,0,3,2] [] [] t198046 = true := by
  decide +kernel
def t198045 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198045_ok : checkTreeNode 12 85 14 [1,8,6,12,10,0,4,7,0,3,2] [13] [] t198045 = true := by
  decide +kernel
def t198044 : CertTree := (.conflictDup 2 4 8 10)
theorem t198044_ok : checkTreeNode 12 85 14 [1,8,6,10,12,0,4,7,13,3,2] [] [] t198044 = true := by
  decide +kernel
def t198043 : CertTree := (.conflictDup 1 4 5 8)
theorem t198043_ok : checkTreeNode 12 85 14 [1,8,6,10,12,13,4,7,0,3,2] [] [] t198043 = true := by
  decide +kernel
def t198042 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198042_ok : checkTreeNode 12 85 14 [1,8,6,10,12,0,4,7,0,3,2] [13] [] t198042 = true := by
  decide +kernel
def t198041 : CertTree := (.conflictDup 0 3 8 10)
theorem t198041_ok : checkTreeNode 12 85 14 [1,9,6,0,0,7,4,8,13,3,2] [] [] t198041 = true := by
  decide +kernel
def t198040 : CertTree := (.branch false t206871 [(3,t206872),(8,t206873)])
theorem t198040_ok : checkTreeNode 12 85 14 [1,9,6,0,13,7,4,8,0,3,2] [] [] t198040 = true := by
  dsimp only [t198040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206871_ok,t206872_ok,t206873_ok]
  decide +kernel
def t198039 : CertTree := (.conflictDup 2 4 5 8)
theorem t198039_ok : checkTreeNode 12 85 14 [1,9,6,13,0,7,4,8,0,3,2] [] [] t198039 = true := by
  decide +kernel
def t198038 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t198038_ok : checkTreeNode 12 85 14 [1,9,6,0,0,7,4,8,0,3,2] [13] [] t198038 = true := by
  decide +kernel
def t198037 : CertTree := (.conflictDup 3 6 7 10)
theorem t198037_ok : checkTreeNode 12 85 14 [1,0,6,10,8,7,4,13,9,3,2] [] [] t198037 = true := by
  decide +kernel
def t198036 : CertTree := (.conflictDup 0 2 8 11)
theorem t198036_ok : checkTreeNode 12 85 14 [1,13,6,10,8,7,4,0,9,3,2] [] [] t198036 = true := by
  decide +kernel
def t198035 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t198035_ok : checkTreeNode 12 85 14 [1,0,6,10,8,7,4,0,9,3,2] [13] [] t198035 = true := by
  decide +kernel
def t198034 : CertTree := (.conflictDup 6 8 8 10)
theorem t198034_ok : checkTreeNode 12 85 14 [1,8,6,0,10,7,4,12,13,3,2] [] [] t198034 = true := by
  decide +kernel
def t198033 : CertTree := (.conflictDup 3 5 5 8)
theorem t198033_ok : checkTreeNode 12 85 14 [1,8,6,13,10,7,4,12,0,3,2] [] [] t198033 = true := by
  decide +kernel
def t198032 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198032_ok : checkTreeNode 12 85 14 [1,8,6,0,10,7,4,12,0,3,2] [13] [] t198032 = true := by
  decide +kernel
def t198031 : CertTree := (.conflictDup 2 4 8 11)
theorem t198031_ok : checkTreeNode 12 85 14 [1,8,6,12,10,7,4,0,13,3,2] [] [] t198031 = true := by
  decide +kernel
def t198030 : CertTree := (.conflictDup 4 6 6 8)
theorem t198030_ok : checkTreeNode 12 85 14 [1,8,6,12,10,7,4,13,0,3,2] [] [] t198030 = true := by
  decide +kernel
def t198029 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t198029_ok : checkTreeNode 12 85 14 [1,8,6,12,10,7,4,0,0,3,2] [13] [] t198029 = true := by
  decide +kernel
def t198028 : CertTree := (.conflictDup 2 4 8 10)
theorem t198028_ok : checkTreeNode 12 85 14 [1,8,6,10,12,7,4,0,13,3,2] [] [] t198028 = true := by
  decide +kernel
def t198027 : CertTree := (.conflictDup 1 4 5 8)
theorem t198027_ok : checkTreeNode 12 85 14 [1,8,6,10,12,7,4,13,0,3,2] [] [] t198027 = true := by
  decide +kernel
def t198026 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t198026_ok : checkTreeNode 12 85 14 [1,8,6,10,12,7,4,0,0,3,2] [13] [] t198026 = true := by
  decide +kernel
def t198025 : CertTree := (.branch false t206868 [(5,t206869),(7,t206870)])
theorem t198025_ok : checkTreeNode 12 85 14 [1,9,6,12,7,0,4,0,8,3,2] [] [] t198025 = true := by
  dsimp only [t198025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206868_ok,t206869_ok,t206870_ok]
  decide +kernel
def t198024 : CertTree := (.conflictDup 3 5 8 11)
theorem t198024_ok : checkTreeNode 12 85 14 [1,9,6,11,7,0,4,8,13,3,2] [] [] t198024 = true := by
  decide +kernel
def t198023 : CertTree := (.conflictDup 2 4 5 7)
theorem t198023_ok : checkTreeNode 12 85 14 [1,9,6,11,7,13,4,8,0,3,2] [] [] t198023 = true := by
  decide +kernel
def t198022 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198022_ok : checkTreeNode 12 85 14 [1,9,6,11,7,0,4,8,0,3,2] [13] [] t198022 = true := by
  decide +kernel
def t198021 : CertTree := (.branch false t206865 [(3,t206866),(8,t206867)])
theorem t198021_ok : checkTreeNode 12 85 14 [1,10,6,0,7,8,4,9,0,3,2] [] [] t198021 = true := by
  dsimp only [t198021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206865_ok,t206866_ok,t206867_ok]
  decide +kernel
def t178662 : CertTree := (.advance 5 7 t198064)
theorem t178662_ok : checkTreeNode 12 85 13 [1,0,6,8,11,9,4,0,7,3,2] [] [] t178662 = true := by
  dsimp only [t178662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198064_ok]
  decide +kernel
def t178661 : CertTree := (.branch false t198061 [(1,t198062),(7,t198063)])
theorem t178661_ok : checkTreeNode 12 85 13 [1,0,6,8,9,11,4,0,7,3,2] [] [] t178661 = true := by
  dsimp only [t178661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198061_ok,t198062_ok,t198063_ok]
  decide +kernel
def t178660 : CertTree := (.branch false t198057 [(3,t198058),(4,t198059),(8,t198060)])
theorem t178660_ok : checkTreeNode 12 85 13 [1,9,6,0,0,8,4,7,0,3,2] [] [] t178660 = true := by
  dsimp only [t178660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198057_ok,t198058_ok,t198059_ok,t198060_ok]
  decide +kernel
def t178659 : CertTree := (.conflictDup 1 3 8 10)
theorem t178659_ok : checkTreeNode 12 85 13 [1,9,6,0,8,0,4,7,12,3,2] [] [] t178659 = true := by
  decide +kernel
def t178658 : CertTree := (.conflictDup 0 3 5 7)
theorem t178658_ok : checkTreeNode 12 85 13 [1,9,6,0,8,12,4,7,0,3,2] [] [] t178658 = true := by
  decide +kernel
def t178657 : CertTree := (.branch false t198054 [(5,t198055),(8,t198056)])
theorem t178657_ok : checkTreeNode 12 85 13 [1,9,6,12,8,0,4,7,0,3,2] [] [] t178657 = true := by
  dsimp only [t178657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198054_ok,t198055_ok,t198056_ok]
  decide +kernel
def t178656 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t178656_ok : checkTreeNode 12 85 13 [1,9,6,0,8,0,4,7,0,3,2] [12] [] t178656 = true := by
  decide +kernel
def t178655 : CertTree := (.conflictDup 1 3 8 10)
theorem t178655_ok : checkTreeNode 12 85 13 [1,9,6,8,0,0,4,7,12,3,2] [] [] t178655 = true := by
  decide +kernel
def t178654 : CertTree := (.conflictDup 1 4 5 8)
theorem t178654_ok : checkTreeNode 12 85 13 [1,9,6,8,0,12,4,7,0,3,2] [] [] t178654 = true := by
  decide +kernel
def t178653 : CertTree := (.branch false t198051 [(5,t198052),(8,t198053)])
theorem t178653_ok : checkTreeNode 12 85 13 [1,9,6,8,12,0,4,7,0,3,2] [] [] t178653 = true := by
  dsimp only [t178653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198051_ok,t198052_ok,t198053_ok]
  decide +kernel
def t178652 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t178652_ok : checkTreeNode 12 85 13 [1,9,6,8,0,0,4,7,0,3,2] [12] [] t178652 = true := by
  decide +kernel
def t178651 : CertTree := (.conflictDup 0 3 8 10)
theorem t178651_ok : checkTreeNode 12 85 13 [1,8,6,0,10,0,4,7,12,3,2] [] [] t178651 = true := by
  decide +kernel
def t178650 : CertTree := (.branch false t198048 [(3,t198049),(8,t198050)])
theorem t178650_ok : checkTreeNode 12 85 13 [1,8,6,0,10,12,4,7,0,3,2] [] [] t178650 = true := by
  dsimp only [t178650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198048_ok,t198049_ok,t198050_ok]
  decide +kernel
def t178649 : CertTree := (.branch false t198045 [(5,t198046),(8,t198047)])
theorem t178649_ok : checkTreeNode 12 85 13 [1,8,6,12,10,0,4,7,0,3,2] [] [] t178649 = true := by
  dsimp only [t178649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198045_ok,t198046_ok,t198047_ok]
  decide +kernel
def t178648 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t178648_ok : checkTreeNode 12 85 13 [1,8,6,0,10,0,4,7,0,3,2] [12] [] t178648 = true := by
  decide +kernel
def t178647 : CertTree := (.conflictDup 0 3 8 10)
theorem t178647_ok : checkTreeNode 12 85 13 [1,8,6,10,0,0,4,7,12,3,2] [] [] t178647 = true := by
  decide +kernel
def t178646 : CertTree := (.conflictDup 2 4 5 7)
theorem t178646_ok : checkTreeNode 12 85 13 [1,8,6,10,0,12,4,7,0,3,2] [] [] t178646 = true := by
  decide +kernel
def t178645 : CertTree := (.branch false t198042 [(5,t198043),(8,t198044)])
theorem t178645_ok : checkTreeNode 12 85 13 [1,8,6,10,12,0,4,7,0,3,2] [] [] t178645 = true := by
  dsimp only [t178645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198042_ok,t198043_ok,t198044_ok]
  decide +kernel
def t178644 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t178644_ok : checkTreeNode 12 85 13 [1,8,6,10,0,0,4,7,0,3,2] [12] [] t178644 = true := by
  decide +kernel
def t178643 : CertTree := (.branch false t198038 [(3,t198039),(4,t198040),(8,t198041)])
theorem t178643_ok : checkTreeNode 12 85 13 [1,9,6,0,0,7,4,8,0,3,2] [] [] t178643 = true := by
  dsimp only [t178643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198038_ok,t198039_ok,t198040_ok,t198041_ok]
  decide +kernel
def t178642 : CertTree := (.branch false t198035 [(1,t198036),(7,t198037)])
theorem t178642_ok : checkTreeNode 12 85 13 [1,0,6,10,8,7,4,0,9,3,2] [] [] t178642 = true := by
  dsimp only [t178642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198035_ok,t198036_ok,t198037_ok]
  decide +kernel
def t178641 : CertTree := (.conflictDup 4 6 6 8)
theorem t178641_ok : checkTreeNode 12 85 13 [1,0,6,8,9,7,4,12,10,3,2] [] [] t178641 = true := by
  decide +kernel
def t178640 : CertTree := (.conflictDup 0 2 8 10)
theorem t178640_ok : checkTreeNode 12 85 13 [1,12,6,8,9,7,4,0,10,3,2] [] [] t178640 = true := by
  decide +kernel
def t178639 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t178639_ok : checkTreeNode 12 85 13 [1,0,6,8,9,7,4,0,10,3,2] [12] [] t178639 = true := by
  decide +kernel
def t178638 : CertTree := (.conflictDup 1 3 8 10)
theorem t178638_ok : checkTreeNode 12 85 13 [1,9,6,8,0,7,4,0,12,3,2] [] [] t178638 = true := by
  decide +kernel
def t178637 : CertTree := (.conflictDup 0 3 6 8)
theorem t178637_ok : checkTreeNode 12 85 13 [1,9,6,8,0,7,4,12,0,3,2] [] [] t178637 = true := by
  decide +kernel
def t178636 : CertTree := (.conflictDup 1 4 4 7)
theorem t178636_ok : checkTreeNode 12 85 13 [1,9,6,8,12,7,4,0,0,3,2] [] [] t178636 = true := by
  decide +kernel
def t178635 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178635_ok : checkTreeNode 12 85 13 [1,9,6,8,0,7,4,0,0,3,2] [12] [] t178635 = true := by
  decide +kernel
def t178634 : CertTree := (.conflictDup 4 6 8 11)
theorem t178634_ok : checkTreeNode 12 85 13 [1,8,6,0,10,7,4,0,12,3,2] [] [] t178634 = true := by
  decide +kernel
def t178633 : CertTree := (.branch false t198032 [(3,t198033),(8,t198034)])
theorem t178633_ok : checkTreeNode 12 85 13 [1,8,6,0,10,7,4,12,0,3,2] [] [] t178633 = true := by
  dsimp only [t178633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198032_ok,t198033_ok,t198034_ok]
  decide +kernel
def t178632 : CertTree := (.branch false t198029 [(7,t198030),(8,t198031)])
theorem t178632_ok : checkTreeNode 12 85 13 [1,8,6,12,10,7,4,0,0,3,2] [] [] t178632 = true := by
  dsimp only [t178632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198029_ok,t198030_ok,t198031_ok]
  decide +kernel
def t178631 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t178631_ok : checkTreeNode 12 85 13 [1,8,6,0,10,7,4,0,0,3,2] [12] [] t178631 = true := by
  decide +kernel
def t178630 : CertTree := (.conflictDup 0 3 8 10)
theorem t178630_ok : checkTreeNode 12 85 13 [1,8,6,10,0,7,4,0,12,3,2] [] [] t178630 = true := by
  decide +kernel
def t178629 : CertTree := (.conflictDup 2 4 6 8)
theorem t178629_ok : checkTreeNode 12 85 13 [1,8,6,10,0,7,4,12,0,3,2] [] [] t178629 = true := by
  decide +kernel
def t178628 : CertTree := (.branch false t198026 [(7,t198027),(8,t198028)])
theorem t178628_ok : checkTreeNode 12 85 13 [1,8,6,10,12,7,4,0,0,3,2] [] [] t178628 = true := by
  dsimp only [t178628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198026_ok,t198027_ok,t198028_ok]
  decide +kernel
def t178627 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178627_ok : checkTreeNode 12 85 13 [1,8,6,10,0,7,4,0,0,3,2] [12] [] t178627 = true := by
  decide +kernel
def t178626 : CertTree := (.conflictDup 3 5 6 8)
theorem t178626_ok : checkTreeNode 12 85 13 [1,0,6,9,7,10,4,12,8,3,2] [] [] t178626 = true := by
  decide +kernel
def t178625 : CertTree := (.conflictDup 0 2 8 11)
theorem t178625_ok : checkTreeNode 12 85 13 [1,12,6,9,7,10,4,0,8,3,2] [] [] t178625 = true := by
  decide +kernel
def t178624 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t178624_ok : checkTreeNode 12 85 13 [1,0,6,9,7,10,4,0,8,3,2] [12] [] t178624 = true := by
  decide +kernel
def t178623 : CertTree := (.conflictDup 0 3 6 8)
theorem t178623_ok : checkTreeNode 12 85 13 [1,9,6,0,7,0,4,12,8,3,2] [] [] t178623 = true := by
  decide +kernel
def t178622 : CertTree := (.conflictDup 0 3 5 7)
theorem t178622_ok : checkTreeNode 12 85 13 [1,9,6,0,7,12,4,0,8,3,2] [] [] t178622 = true := by
  decide +kernel
def t178621 : CertTree := (.advance 8 11 t198025)
theorem t178621_ok : checkTreeNode 12 85 13 [1,9,6,12,7,0,4,0,8,3,2] [] [] t178621 = true := by
  dsimp only [t178621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198025_ok]
  decide +kernel
def t178620 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t178620_ok : checkTreeNode 12 85 13 [1,9,6,0,7,0,4,0,8,3,2] [12] [] t178620 = true := by
  decide +kernel
def t178619 : CertTree := (.branch false t198022 [(5,t198023),(8,t198024)])
theorem t178619_ok : checkTreeNode 12 85 13 [1,9,6,11,7,0,4,8,0,3,2] [] [] t178619 = true := by
  dsimp only [t178619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198022_ok,t198023_ok,t198024_ok]
  decide +kernel
def t178618 : CertTree := (.advance 6 8 t198021)
theorem t178618_ok : checkTreeNode 12 85 13 [1,10,6,0,7,8,4,9,0,3,2] [] [] t178618 = true := by
  dsimp only [t178618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198021_ok]
  decide +kernel
def t178617 : CertTree := (.conflictDup 0 3 8 11)
theorem t178617_ok : checkTreeNode 12 85 13 [1,10,6,8,7,0,4,9,12,3,2] [] [] t178617 = true := by
  decide +kernel
def t178616 : CertTree := (.conflictDup 0 4 5 8)
theorem t178616_ok : checkTreeNode 12 85 13 [1,10,6,8,7,12,4,9,0,3,2] [] [] t178616 = true := by
  decide +kernel
def t178615 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178615_ok : checkTreeNode 12 85 13 [1,10,6,8,7,0,4,9,0,3,2] [12] [] t178615 = true := by
  decide +kernel
def t146054 : CertTree := (.conflictDup 4 7 7 10)
theorem t146054_ok : checkTreeNode 12 85 12 [1,0,6,0,8,9,4,11,7,3,2] [] [] t146054 = true := by
  decide +kernel
def t146053 : CertTree := (.conflictDup 2 4 4 6)
theorem t146053_ok : checkTreeNode 12 85 12 [1,0,6,11,8,9,4,0,7,3,2] [] [] t146053 = true := by
  decide +kernel
def t146052 : CertTree := (.conflictDup 0 2 8 11)
theorem t146052_ok : checkTreeNode 12 85 12 [1,11,6,0,8,9,4,0,7,3,2] [] [] t146052 = true := by
  decide +kernel
def t146051 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t146051_ok : checkTreeNode 12 85 12 [1,0,6,0,8,9,4,0,7,3,2] [11] [] t146051 = true := by
  decide +kernel
def t146050 : CertTree := (.conflictDup 2 5 7 11)
theorem t146050_ok : checkTreeNode 12 85 12 [1,0,6,9,8,0,4,11,7,3,2] [] [] t146050 = true := by
  decide +kernel
def t146049 : CertTree := (.conflictDup 2 4 5 7)
theorem t146049_ok : checkTreeNode 12 85 12 [1,0,6,9,8,11,4,0,7,3,2] [] [] t146049 = true := by
  decide +kernel
def t146048 : CertTree := (.conflictDup 0 2 8 11)
theorem t146048_ok : checkTreeNode 12 85 12 [1,11,6,9,8,0,4,0,7,3,2] [] [] t146048 = true := by
  decide +kernel
def t146047 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t146047_ok : checkTreeNode 12 85 12 [1,0,6,9,8,0,4,0,7,3,2] [11] [] t146047 = true := by
  decide +kernel
def t146046 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146046_ok : checkTreeNode 12 85 12 [1,0,6,8,0,9,4,11,7,3,2] [] [] t146046 = true := by
  decide +kernel
def t146045 : CertTree := (.advance 8 11 t178662)
theorem t146045_ok : checkTreeNode 12 85 12 [1,0,6,8,11,9,4,0,7,3,2] [] [] t146045 = true := by
  dsimp only [t146045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178662_ok]
  decide +kernel
def t146044 : CertTree := (.conflictDup 0 2 8 11)
theorem t146044_ok : checkTreeNode 12 85 12 [1,11,6,8,0,9,4,0,7,3,2] [] [] t146044 = true := by
  decide +kernel
def t146043 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t146043_ok : checkTreeNode 12 85 12 [1,0,6,8,0,9,4,0,7,3,2] [11] [] t146043 = true := by
  decide +kernel
def t146042 : CertTree := (.conflictDup 2 5 7 11)
theorem t146042_ok : checkTreeNode 12 85 12 [1,0,6,8,9,0,4,11,7,3,2] [] [] t146042 = true := by
  decide +kernel
def t146041 : CertTree := (.advance 8 11 t178661)
theorem t146041_ok : checkTreeNode 12 85 12 [1,0,6,8,9,11,4,0,7,3,2] [] [] t146041 = true := by
  dsimp only [t146041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178661_ok]
  decide +kernel
def t146040 : CertTree := (.conflictDup 0 2 8 11)
theorem t146040_ok : checkTreeNode 12 85 12 [1,11,6,8,9,0,4,0,7,3,2] [] [] t146040 = true := by
  decide +kernel
def t146039 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t146039_ok : checkTreeNode 12 85 12 [1,0,6,8,9,0,4,0,7,3,2] [11] [] t146039 = true := by
  decide +kernel
def t146038 : CertTree := (.advance 5 7 t178660)
theorem t146038_ok : checkTreeNode 12 85 12 [1,9,6,0,0,8,4,7,0,3,2] [] [] t146038 = true := by
  dsimp only [t146038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178660_ok]
  decide +kernel
def t146037 : CertTree := (.branch false t178656 [(3,t178657),(5,t178658),(8,t178659)])
theorem t146037_ok : checkTreeNode 12 85 12 [1,9,6,0,8,0,4,7,0,3,2] [] [] t146037 = true := by
  dsimp only [t146037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178656_ok,t178657_ok,t178658_ok,t178659_ok]
  decide +kernel
def t146036 : CertTree := (.branch false t178652 [(4,t178653),(5,t178654),(8,t178655)])
theorem t146036_ok : checkTreeNode 12 85 12 [1,9,6,8,0,0,4,7,0,3,2] [] [] t146036 = true := by
  dsimp only [t146036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178652_ok,t178653_ok,t178654_ok,t178655_ok]
  decide +kernel
def t146035 : CertTree := (.branch false t178648 [(3,t178649),(5,t178650),(8,t178651)])
theorem t146035_ok : checkTreeNode 12 85 12 [1,8,6,0,10,0,4,7,0,3,2] [] [] t146035 = true := by
  dsimp only [t146035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178648_ok,t178649_ok,t178650_ok,t178651_ok]
  decide +kernel
def t146034 : CertTree := (.branch false t178644 [(4,t178645),(5,t178646),(8,t178647)])
theorem t146034_ok : checkTreeNode 12 85 12 [1,8,6,10,0,0,4,7,0,3,2] [] [] t146034 = true := by
  dsimp only [t146034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178644_ok,t178645_ok,t178646_ok,t178647_ok]
  decide +kernel
def t146033 : CertTree := (.advance 6 8 t178643)
theorem t146033_ok : checkTreeNode 12 85 12 [1,9,6,0,0,7,4,8,0,3,2] [] [] t146033 = true := by
  dsimp only [t146033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178643_ok]
  decide +kernel
def t146032 : CertTree := (.advance 8 10 t178642)
theorem t146032_ok : checkTreeNode 12 85 12 [1,0,6,10,8,7,4,0,9,3,2] [] [] t146032 = true := by
  dsimp only [t146032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178642_ok]
  decide +kernel
def t146031 : CertTree := (.branch false t178639 [(1,t178640),(7,t178641)])
theorem t146031_ok : checkTreeNode 12 85 12 [1,0,6,8,9,7,4,0,10,3,2] [] [] t146031 = true := by
  dsimp only [t146031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178639_ok,t178640_ok,t178641_ok]
  decide +kernel
def t146030 : CertTree := (.branch false t178635 [(4,t178636),(7,t178637),(8,t178638)])
theorem t146030_ok : checkTreeNode 12 85 12 [1,9,6,8,0,7,4,0,0,3,2] [] [] t146030 = true := by
  dsimp only [t146030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178635_ok,t178636_ok,t178637_ok,t178638_ok]
  decide +kernel
def t146029 : CertTree := (.branch false t178631 [(3,t178632),(7,t178633),(8,t178634)])
theorem t146029_ok : checkTreeNode 12 85 12 [1,8,6,0,10,7,4,0,0,3,2] [] [] t146029 = true := by
  dsimp only [t146029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178631_ok,t178632_ok,t178633_ok,t178634_ok]
  decide +kernel
def t146028 : CertTree := (.branch false t178627 [(4,t178628),(7,t178629),(8,t178630)])
theorem t146028_ok : checkTreeNode 12 85 12 [1,8,6,10,0,7,4,0,0,3,2] [] [] t146028 = true := by
  dsimp only [t146028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178627_ok,t178628_ok,t178629_ok,t178630_ok]
  decide +kernel
def t146027 : CertTree := (.branch false t178624 [(1,t178625),(7,t178626)])
theorem t146027_ok : checkTreeNode 12 85 12 [1,0,6,9,7,10,4,0,8,3,2] [] [] t146027 = true := by
  dsimp only [t146027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178624_ok,t178625_ok,t178626_ok]
  decide +kernel
def t146026 : CertTree := (.branch false t178620 [(3,t178621),(5,t178622),(7,t178623)])
theorem t146026_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,4,0,8,3,2] [] [] t146026 = true := by
  dsimp only [t146026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178620_ok,t178621_ok,t178622_ok,t178623_ok]
  decide +kernel
def t146025 : CertTree := (.conflictDup 0 3 8 11)
theorem t146025_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,4,8,11,3,2] [] [] t146025 = true := by
  decide +kernel
def t146024 : CertTree := (.conflictDup 1 3 5 7)
theorem t146024_ok : checkTreeNode 12 85 12 [1,9,6,0,7,11,4,8,0,3,2] [] [] t146024 = true := by
  decide +kernel
def t146023 : CertTree := (.advance 6 8 t178619)
theorem t146023_ok : checkTreeNode 12 85 12 [1,9,6,11,7,0,4,8,0,3,2] [] [] t146023 = true := by
  dsimp only [t146023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178619_ok]
  decide +kernel
def t146022 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146022_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,4,8,0,3,2] [11] [] t146022 = true := by
  decide +kernel
def t146021 : CertTree := (.advance 5 7 t178618)
theorem t146021_ok : checkTreeNode 12 85 12 [1,10,6,0,7,8,4,9,0,3,2] [] [] t146021 = true := by
  dsimp only [t146021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178618_ok]
  decide +kernel
def t146020 : CertTree := (.branch false t178615 [(5,t178616),(8,t178617)])
theorem t146020_ok : checkTreeNode 12 85 12 [1,10,6,8,7,0,4,9,0,3,2] [] [] t146020 = true := by
  dsimp only [t146020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178615_ok,t178616_ok,t178617_ok]
  decide +kernel
def t146019 : CertTree := (.conflictDup 2 4 8 11)
theorem t146019_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,4,0,11,3,2] [] [] t146019 = true := by
  decide +kernel
def t146018 : CertTree := (.conflictDup 0 3 6 8)
theorem t146018_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,4,11,0,3,2] [] [] t146018 = true := by
  decide +kernel
def t146017 : CertTree := (.conflictDup 0 3 5 7)
theorem t146017_ok : checkTreeNode 12 85 12 [1,8,6,10,7,11,4,0,0,3,2] [] [] t146017 = true := by
  decide +kernel
def t146016 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146016_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,4,0,0,3,2] [11] [] t146016 = true := by
  decide +kernel
def t106460 : CertTree := (.branch false t146051 [(1,t146052),(3,t146053),(7,t146054)])
theorem t106460_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,4,0,7,3,2] [] [] t106460 = true := by
  dsimp only [t106460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146051_ok,t146052_ok,t146053_ok,t146054_ok]
  decide +kernel
def t106459 : CertTree := (.branch false t146047 [(1,t146048),(5,t146049),(7,t146050)])
theorem t106459_ok : checkTreeNode 12 85 11 [1,0,6,9,8,0,4,0,7,3,2] [] [] t106459 = true := by
  dsimp only [t106459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146047_ok,t146048_ok,t146049_ok,t146050_ok]
  decide +kernel
def t106458 : CertTree := (.branch false t146043 [(1,t146044),(4,t146045),(7,t146046)])
theorem t106458_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,4,0,7,3,2] [] [] t106458 = true := by
  dsimp only [t106458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146043_ok,t146044_ok,t146045_ok,t146046_ok]
  decide +kernel
def t106457 : CertTree := (.branch false t146039 [(1,t146040),(5,t146041),(7,t146042)])
theorem t106457_ok : checkTreeNode 12 85 11 [1,0,6,8,9,0,4,0,7,3,2] [] [] t106457 = true := by
  dsimp only [t106457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146039_ok,t146040_ok,t146041_ok,t146042_ok]
  decide +kernel
def t106456 : CertTree := (.conflictDup 4 6 7 9)
theorem t106456_ok : checkTreeNode 12 85 11 [1,0,6,0,9,8,4,7,10,3,2] [] [] t106456 = true := by
  decide +kernel
def t106455 : CertTree := (.conflictDup 3 5 5 8)
theorem t106455_ok : checkTreeNode 12 85 11 [1,0,6,10,9,8,4,7,0,3,2] [] [] t106455 = true := by
  decide +kernel
def t106454 : CertTree := (.conflictDup 0 2 6 8)
theorem t106454_ok : checkTreeNode 12 85 11 [1,10,6,0,9,8,4,7,0,3,2] [] [] t106454 = true := by
  decide +kernel
def t106453 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106453_ok : checkTreeNode 12 85 11 [1,0,6,0,9,8,4,7,0,3,2] [10] [] t106453 = true := by
  decide +kernel
def t106452 : CertTree := (.conflictDup 2 4 8 11)
theorem t106452_ok : checkTreeNode 12 85 11 [1,0,6,9,0,8,4,7,10,3,2] [] [] t106452 = true := by
  decide +kernel
def t106451 : CertTree := (.conflictDup 3 5 5 8)
theorem t106451_ok : checkTreeNode 12 85 11 [1,0,6,9,10,8,4,7,0,3,2] [] [] t106451 = true := by
  decide +kernel
def t106450 : CertTree := (.conflictDup 0 2 6 8)
theorem t106450_ok : checkTreeNode 12 85 11 [1,10,6,9,0,8,4,7,0,3,2] [] [] t106450 = true := by
  decide +kernel
def t106449 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106449_ok : checkTreeNode 12 85 11 [1,0,6,9,0,8,4,7,0,3,2] [10] [] t106449 = true := by
  decide +kernel
def t106448 : CertTree := (.advance 6 8 t146038)
theorem t106448_ok : checkTreeNode 12 85 11 [1,9,6,0,0,8,4,7,0,3,2] [] [] t106448 = true := by
  dsimp only [t106448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146038_ok]
  decide +kernel
def t106447 : CertTree := (.conflictDup 5 7 8 10)
theorem t106447_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,4,7,10,3,2] [] [] t106447 = true := by
  decide +kernel
def t106446 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t106446_ok : checkTreeNode 12 85 11 [1,0,6,10,8,9,4,7,0,3,2] [] [] t106446 = true := by
  decide +kernel
def t106445 : CertTree := (.conflictDup 0 2 6 8)
theorem t106445_ok : checkTreeNode 12 85 11 [1,10,6,0,8,9,4,7,0,3,2] [] [] t106445 = true := by
  decide +kernel
def t106444 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106444_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,4,7,0,3,2] [10] [] t106444 = true := by
  decide +kernel
def t106443 : CertTree := (.conflictDup 2 4 8 11)
theorem t106443_ok : checkTreeNode 12 85 11 [1,0,6,9,8,0,4,7,10,3,2] [] [] t106443 = true := by
  decide +kernel
def t106442 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106442_ok : checkTreeNode 12 85 11 [1,0,6,9,8,10,4,7,0,3,2] [] [] t106442 = true := by
  decide +kernel
def t106441 : CertTree := (.conflictDup 0 2 6 8)
theorem t106441_ok : checkTreeNode 12 85 11 [1,10,6,9,8,0,4,7,0,3,2] [] [] t106441 = true := by
  decide +kernel
def t106440 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106440_ok : checkTreeNode 12 85 11 [1,0,6,9,8,0,4,7,0,3,2] [10] [] t106440 = true := by
  decide +kernel
def t106439 : CertTree := (.advance 6 8 t146037)
theorem t106439_ok : checkTreeNode 12 85 11 [1,9,6,0,8,0,4,7,0,3,2] [] [] t106439 = true := by
  dsimp only [t106439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146037_ok]
  decide +kernel
def t106438 : CertTree := (.conflictDup 5 7 8 10)
theorem t106438_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,4,7,10,3,2] [] [] t106438 = true := by
  decide +kernel
def t106437 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t106437_ok : checkTreeNode 12 85 11 [1,0,6,8,10,9,4,7,0,3,2] [] [] t106437 = true := by
  decide +kernel
def t106436 : CertTree := (.conflictDup 0 2 6 8)
theorem t106436_ok : checkTreeNode 12 85 11 [1,10,6,8,0,9,4,7,0,3,2] [] [] t106436 = true := by
  decide +kernel
def t106435 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106435_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,4,7,0,3,2] [10] [] t106435 = true := by
  decide +kernel
def t106434 : CertTree := (.conflictDup 3 5 7 9)
theorem t106434_ok : checkTreeNode 12 85 11 [1,0,6,8,9,0,4,7,10,3,2] [] [] t106434 = true := by
  decide +kernel
def t106433 : CertTree := (.conflictDup 2 4 5 7)
theorem t106433_ok : checkTreeNode 12 85 11 [1,0,6,8,9,10,4,7,0,3,2] [] [] t106433 = true := by
  decide +kernel
def t106432 : CertTree := (.conflictDup 0 2 6 8)
theorem t106432_ok : checkTreeNode 12 85 11 [1,10,6,8,9,0,4,7,0,3,2] [] [] t106432 = true := by
  decide +kernel
def t106431 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106431_ok : checkTreeNode 12 85 11 [1,0,6,8,9,0,4,7,0,3,2] [10] [] t106431 = true := by
  decide +kernel
def t106430 : CertTree := (.advance 6 8 t146036)
theorem t106430_ok : checkTreeNode 12 85 11 [1,9,6,8,0,0,4,7,0,3,2] [] [] t106430 = true := by
  dsimp only [t106430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146036_ok]
  decide +kernel
def t106429 : CertTree := (.conflictDup 0 3 8 11)
theorem t106429_ok : checkTreeNode 12 85 11 [1,8,6,0,0,0,4,7,10,3,2] [] [] t106429 = true := by
  decide +kernel
def t106428 : CertTree := (.conflictDup 1 3 5 7)
theorem t106428_ok : checkTreeNode 12 85 11 [1,8,6,0,0,10,4,7,0,3,2] [] [] t106428 = true := by
  decide +kernel
def t106427 : CertTree := (.advance 6 8 t146035)
theorem t106427_ok : checkTreeNode 12 85 11 [1,8,6,0,10,0,4,7,0,3,2] [] [] t106427 = true := by
  dsimp only [t106427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146035_ok]
  decide +kernel
def t106426 : CertTree := (.advance 6 8 t146034)
theorem t106426_ok : checkTreeNode 12 85 11 [1,8,6,10,0,0,4,7,0,3,2] [] [] t106426 = true := by
  dsimp only [t106426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146034_ok]
  decide +kernel
def t106425 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t106425_ok : checkTreeNode 12 85 11 [1,8,6,0,0,0,4,7,0,3,2] [10] [] t106425 = true := by
  decide +kernel
def t106424 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t106424_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,4,8,10,3,2] [] [] t106424 = true := by
  decide +kernel
def t106423 : CertTree := (.conflictDup 3 5 5 8)
theorem t106423_ok : checkTreeNode 12 85 11 [1,0,6,10,9,7,4,8,0,3,2] [] [] t106423 = true := by
  decide +kernel
def t106422 : CertTree := (.conflictDup 0 2 5 7)
theorem t106422_ok : checkTreeNode 12 85 11 [1,10,6,0,9,7,4,8,0,3,2] [] [] t106422 = true := by
  decide +kernel
def t106421 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106421_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,4,8,0,3,2] [10] [] t106421 = true := by
  decide +kernel
def t106420 : CertTree := (.conflictDup 2 4 8 11)
theorem t106420_ok : checkTreeNode 12 85 11 [1,0,6,9,0,7,4,8,10,3,2] [] [] t106420 = true := by
  decide +kernel
def t106419 : CertTree := (.conflictDup 3 5 5 8)
theorem t106419_ok : checkTreeNode 12 85 11 [1,0,6,9,10,7,4,8,0,3,2] [] [] t106419 = true := by
  decide +kernel
def t106418 : CertTree := (.conflictDup 0 2 5 7)
theorem t106418_ok : checkTreeNode 12 85 11 [1,10,6,9,0,7,4,8,0,3,2] [] [] t106418 = true := by
  decide +kernel
def t106417 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106417_ok : checkTreeNode 12 85 11 [1,0,6,9,0,7,4,8,0,3,2] [10] [] t106417 = true := by
  decide +kernel
def t106416 : CertTree := (.advance 5 7 t146033)
theorem t106416_ok : checkTreeNode 12 85 11 [1,9,6,0,0,7,4,8,0,3,2] [] [] t106416 = true := by
  dsimp only [t106416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146033_ok]
  decide +kernel
def t106415 : CertTree := (.conflictDup 6 8 8 11)
theorem t106415_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,4,10,9,3,2] [] [] t106415 = true := by
  decide +kernel
def t106414 : CertTree := (.advance 5 7 t146032)
theorem t106414_ok : checkTreeNode 12 85 11 [1,0,6,10,8,7,4,0,9,3,2] [] [] t106414 = true := by
  dsimp only [t106414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146032_ok]
  decide +kernel
def t106413 : CertTree := (.conflictDup 0 2 5 7)
theorem t106413_ok : checkTreeNode 12 85 11 [1,10,6,0,8,7,4,0,9,3,2] [] [] t106413 = true := by
  decide +kernel
def t106412 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t106412_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,4,0,9,3,2] [10] [] t106412 = true := by
  decide +kernel
def t106411 : CertTree := (.conflictDup 4 6 8 11)
theorem t106411_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,4,9,10,3,2] [] [] t106411 = true := by
  decide +kernel
def t106410 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106410_ok : checkTreeNode 12 85 11 [1,0,6,10,8,7,4,9,0,3,2] [] [] t106410 = true := by
  decide +kernel
def t106409 : CertTree := (.conflictDup 0 2 5 7)
theorem t106409_ok : checkTreeNode 12 85 11 [1,10,6,0,8,7,4,9,0,3,2] [] [] t106409 = true := by
  decide +kernel
def t106408 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106408_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,4,9,0,3,2] [10] [] t106408 = true := by
  decide +kernel
def t106407 : CertTree := (.conflictDup 6 8 8 10)
theorem t106407_ok : checkTreeNode 12 85 11 [1,0,6,8,0,7,4,9,10,3,2] [] [] t106407 = true := by
  decide +kernel
def t106406 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106406_ok : checkTreeNode 12 85 11 [1,0,6,8,10,7,4,9,0,3,2] [] [] t106406 = true := by
  decide +kernel
def t106405 : CertTree := (.conflictDup 0 2 5 7)
theorem t106405_ok : checkTreeNode 12 85 11 [1,10,6,8,0,7,4,9,0,3,2] [] [] t106405 = true := by
  decide +kernel
def t106404 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106404_ok : checkTreeNode 12 85 11 [1,0,6,8,0,7,4,9,0,3,2] [10] [] t106404 = true := by
  decide +kernel
def t106403 : CertTree := (.advance 5 7 t146031)
theorem t106403_ok : checkTreeNode 12 85 11 [1,0,6,8,9,7,4,0,10,3,2] [] [] t106403 = true := by
  dsimp only [t106403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146031_ok]
  decide +kernel
def t106402 : CertTree := (.conflictDup 2 4 6 8)
theorem t106402_ok : checkTreeNode 12 85 11 [1,0,6,8,9,7,4,10,0,3,2] [] [] t106402 = true := by
  decide +kernel
def t106401 : CertTree := (.conflictDup 0 2 5 7)
theorem t106401_ok : checkTreeNode 12 85 11 [1,10,6,8,9,7,4,0,0,3,2] [] [] t106401 = true := by
  decide +kernel
def t106400 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t106400_ok : checkTreeNode 12 85 11 [1,0,6,8,9,7,4,0,0,3,2] [10] [] t106400 = true := by
  decide +kernel
def t106399 : CertTree := (.advance 5 7 t146030)
theorem t106399_ok : checkTreeNode 12 85 11 [1,9,6,8,0,7,4,0,0,3,2] [] [] t106399 = true := by
  dsimp only [t106399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146030_ok]
  decide +kernel
def t106398 : CertTree := (.conflictDup 0 3 8 11)
theorem t106398_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,4,0,10,3,2] [] [] t106398 = true := by
  decide +kernel
def t106397 : CertTree := (.conflictDup 1 3 6 8)
theorem t106397_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,4,10,0,3,2] [] [] t106397 = true := by
  decide +kernel
def t106396 : CertTree := (.advance 5 7 t146029)
theorem t106396_ok : checkTreeNode 12 85 11 [1,8,6,0,10,7,4,0,0,3,2] [] [] t106396 = true := by
  dsimp only [t106396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146029_ok]
  decide +kernel
def t106395 : CertTree := (.advance 5 7 t146028)
theorem t106395_ok : checkTreeNode 12 85 11 [1,8,6,10,0,7,4,0,0,3,2] [] [] t106395 = true := by
  dsimp only [t106395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146028_ok]
  decide +kernel
def t106394 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t106394_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,4,0,0,3,2] [10] [] t106394 = true := by
  decide +kernel
def t106393 : CertTree := (.conflictDup 2 5 6 9)
theorem t106393_ok : checkTreeNode 12 85 11 [1,0,6,9,7,0,4,10,8,3,2] [] [] t106393 = true := by
  decide +kernel
def t106392 : CertTree := (.advance 8 10 t146027)
theorem t106392_ok : checkTreeNode 12 85 11 [1,0,6,9,7,10,4,0,8,3,2] [] [] t106392 = true := by
  dsimp only [t106392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146027_ok]
  decide +kernel
def t106391 : CertTree := (.conflictDup 0 2 8 10)
theorem t106391_ok : checkTreeNode 12 85 11 [1,10,6,9,7,0,4,0,8,3,2] [] [] t106391 = true := by
  decide +kernel
def t106390 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t106390_ok : checkTreeNode 12 85 11 [1,0,6,9,7,0,4,0,8,3,2] [10] [] t106390 = true := by
  decide +kernel
def t106389 : CertTree := (.advance 8 10 t146026)
theorem t106389_ok : checkTreeNode 12 85 11 [1,9,6,0,7,0,4,0,8,3,2] [] [] t106389 = true := by
  dsimp only [t106389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146026_ok]
  decide +kernel
def t106388 : CertTree := (.conflictDup 5 7 8 10)
theorem t106388_ok : checkTreeNode 12 85 11 [1,0,6,0,7,9,4,8,10,3,2] [] [] t106388 = true := by
  decide +kernel
def t106387 : CertTree := (.conflictDup 2 4 4 6)
theorem t106387_ok : checkTreeNode 12 85 11 [1,0,6,10,7,9,4,8,0,3,2] [] [] t106387 = true := by
  decide +kernel
def t106386 : CertTree := (.conflictDup 1 3 4 6)
theorem t106386_ok : checkTreeNode 12 85 11 [1,10,6,0,7,9,4,8,0,3,2] [] [] t106386 = true := by
  decide +kernel
def t106385 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106385_ok : checkTreeNode 12 85 11 [1,0,6,0,7,9,4,8,0,3,2] [10] [] t106385 = true := by
  decide +kernel
def t106384 : CertTree := (.conflictDup 2 4 8 11)
theorem t106384_ok : checkTreeNode 12 85 11 [1,0,6,9,7,0,4,8,10,3,2] [] [] t106384 = true := by
  decide +kernel
def t106383 : CertTree := (.conflictDup 2 5 5 8)
theorem t106383_ok : checkTreeNode 12 85 11 [1,0,6,9,7,10,4,8,0,3,2] [] [] t106383 = true := by
  decide +kernel
def t106382 : CertTree := (.conflictDup 1 3 3 5)
theorem t106382_ok : checkTreeNode 12 85 11 [1,10,6,9,7,0,4,8,0,3,2] [] [] t106382 = true := by
  decide +kernel
def t106381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106381_ok : checkTreeNode 12 85 11 [1,0,6,9,7,0,4,8,0,3,2] [10] [] t106381 = true := by
  decide +kernel
def t106380 : CertTree := (.branch false t146022 [(3,t146023),(5,t146024),(8,t146025)])
theorem t106380_ok : checkTreeNode 12 85 11 [1,9,6,0,7,0,4,8,0,3,2] [] [] t106380 = true := by
  dsimp only [t106380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146022_ok,t146023_ok,t146024_ok,t146025_ok]
  decide +kernel
def t106379 : CertTree := (.conflictDup 4 6 8 11)
theorem t106379_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,4,9,10,3,2] [] [] t106379 = true := by
  decide +kernel
def t106378 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106378_ok : checkTreeNode 12 85 11 [1,0,6,10,7,8,4,9,0,3,2] [] [] t106378 = true := by
  decide +kernel
def t106377 : CertTree := (.advance 0 2 t146021)
theorem t106377_ok : checkTreeNode 12 85 11 [1,10,6,0,7,8,4,9,0,3,2] [] [] t106377 = true := by
  dsimp only [t106377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146021_ok]
  decide +kernel
def t106376 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106376_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,4,9,0,3,2] [10] [] t106376 = true := by
  decide +kernel
def t106375 : CertTree := (.conflictDup 3 5 8 11)
theorem t106375_ok : checkTreeNode 12 85 11 [1,0,6,8,7,0,4,9,10,3,2] [] [] t106375 = true := by
  decide +kernel
def t106374 : CertTree := (.conflictDup 2 4 5 7)
theorem t106374_ok : checkTreeNode 12 85 11 [1,0,6,8,7,10,4,9,0,3,2] [] [] t106374 = true := by
  decide +kernel
def t106373 : CertTree := (.advance 0 2 t146020)
theorem t106373_ok : checkTreeNode 12 85 11 [1,10,6,8,7,0,4,9,0,3,2] [] [] t106373 = true := by
  dsimp only [t106373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146020_ok]
  decide +kernel
def t106372 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106372_ok : checkTreeNode 12 85 11 [1,0,6,8,7,0,4,9,0,3,2] [10] [] t106372 = true := by
  decide +kernel
def t106371 : CertTree := (.conflictDup 0 3 8 11)
theorem t106371_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,4,0,10,3,2] [] [] t106371 = true := by
  decide +kernel
def t106370 : CertTree := (.conflictDup 1 3 6 8)
theorem t106370_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,4,10,0,3,2] [] [] t106370 = true := by
  decide +kernel
def t106369 : CertTree := (.conflictDup 1 3 5 7)
theorem t106369_ok : checkTreeNode 12 85 11 [1,8,6,0,7,10,4,0,0,3,2] [] [] t106369 = true := by
  decide +kernel
def t106368 : CertTree := (.branch false t146016 [(5,t146017),(7,t146018),(8,t146019)])
theorem t106368_ok : checkTreeNode 12 85 11 [1,8,6,10,7,0,4,0,0,3,2] [] [] t106368 = true := by
  dsimp only [t106368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146016_ok,t146017_ok,t146018_ok,t146019_ok]
  decide +kernel
def t106367 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t106367_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,4,0,0,3,2] [10] [] t106367 = true := by
  decide +kernel
def t68444 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68444_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,4,9,7,3,2] [] [] t68444 = true := by
  decide +kernel
def t68443 : CertTree := (.advance 8 10 t106460)
theorem t68443_ok : checkTreeNode 12 85 10 [1,0,6,0,8,9,4,0,7,3,2] [] [] t68443 = true := by
  dsimp only [t68443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106460_ok]
  decide +kernel
def t68442 : CertTree := (.advance 8 10 t106459)
theorem t68442_ok : checkTreeNode 12 85 10 [1,0,6,9,8,0,4,0,7,3,2] [] [] t68442 = true := by
  dsimp only [t68442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106459_ok]
  decide +kernel
def t68441 : CertTree := (.conflictDup 0 2 8 10)
theorem t68441_ok : checkTreeNode 12 85 10 [1,9,6,0,8,0,4,0,7,3,2] [] [] t68441 = true := by
  decide +kernel
def t68440 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t68440_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,4,0,7,3,2] [9] [] t68440 = true := by
  decide +kernel
def t68439 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68439_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,4,9,7,3,2] [] [] t68439 = true := by
  decide +kernel
def t68438 : CertTree := (.advance 8 10 t106458)
theorem t68438_ok : checkTreeNode 12 85 10 [1,0,6,8,0,9,4,0,7,3,2] [] [] t68438 = true := by
  dsimp only [t68438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106458_ok]
  decide +kernel
def t68437 : CertTree := (.advance 8 10 t106457)
theorem t68437_ok : checkTreeNode 12 85 10 [1,0,6,8,9,0,4,0,7,3,2] [] [] t68437 = true := by
  dsimp only [t68437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106457_ok]
  decide +kernel
def t68436 : CertTree := (.conflictDup 0 2 8 10)
theorem t68436_ok : checkTreeNode 12 85 10 [1,9,6,8,0,0,4,0,7,3,2] [] [] t68436 = true := by
  decide +kernel
def t68435 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t68435_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,4,0,7,3,2] [9] [] t68435 = true := by
  decide +kernel
def t68434 : CertTree := (.conflictDup 5 7 8 10)
theorem t68434_ok : checkTreeNode 12 85 10 [1,0,6,0,0,8,4,7,9,3,2] [] [] t68434 = true := by
  decide +kernel
def t68433 : CertTree := (.branch false t106453 [(1,t106454),(3,t106455),(8,t106456)])
theorem t68433_ok : checkTreeNode 12 85 10 [1,0,6,0,9,8,4,7,0,3,2] [] [] t68433 = true := by
  dsimp only [t68433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106453_ok,t106454_ok,t106455_ok,t106456_ok]
  decide +kernel
def t68432 : CertTree := (.branch false t106449 [(1,t106450),(4,t106451),(8,t106452)])
theorem t68432_ok : checkTreeNode 12 85 10 [1,0,6,9,0,8,4,7,0,3,2] [] [] t68432 = true := by
  dsimp only [t68432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106449_ok,t106450_ok,t106451_ok,t106452_ok]
  decide +kernel
def t68431 : CertTree := (.advance 0 2 t106448)
theorem t68431_ok : checkTreeNode 12 85 10 [1,9,6,0,0,8,4,7,0,3,2] [] [] t68431 = true := by
  dsimp only [t68431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106448_ok]
  decide +kernel
def t68430 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68430_ok : checkTreeNode 12 85 10 [1,0,6,0,0,8,4,7,0,3,2] [9] [] t68430 = true := by
  decide +kernel
def t68429 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68429_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,4,7,9,3,2] [] [] t68429 = true := by
  decide +kernel
def t68428 : CertTree := (.branch false t106444 [(1,t106445),(3,t106446),(8,t106447)])
theorem t68428_ok : checkTreeNode 12 85 10 [1,0,6,0,8,9,4,7,0,3,2] [] [] t68428 = true := by
  dsimp only [t68428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106444_ok,t106445_ok,t106446_ok,t106447_ok]
  decide +kernel
def t68427 : CertTree := (.branch false t106440 [(1,t106441),(5,t106442),(8,t106443)])
theorem t68427_ok : checkTreeNode 12 85 10 [1,0,6,9,8,0,4,7,0,3,2] [] [] t68427 = true := by
  dsimp only [t68427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106440_ok,t106441_ok,t106442_ok,t106443_ok]
  decide +kernel
def t68426 : CertTree := (.advance 0 2 t106439)
theorem t68426_ok : checkTreeNode 12 85 10 [1,9,6,0,8,0,4,7,0,3,2] [] [] t68426 = true := by
  dsimp only [t68426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106439_ok]
  decide +kernel
def t68425 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68425_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,4,7,0,3,2] [9] [] t68425 = true := by
  decide +kernel
def t68424 : CertTree := (.conflictDup 2 4 8 11)
theorem t68424_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,4,7,9,3,2] [] [] t68424 = true := by
  decide +kernel
def t68423 : CertTree := (.branch false t106435 [(1,t106436),(4,t106437),(8,t106438)])
theorem t68423_ok : checkTreeNode 12 85 10 [1,0,6,8,0,9,4,7,0,3,2] [] [] t68423 = true := by
  dsimp only [t68423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106435_ok,t106436_ok,t106437_ok,t106438_ok]
  decide +kernel
def t68422 : CertTree := (.branch false t106431 [(1,t106432),(5,t106433),(8,t106434)])
theorem t68422_ok : checkTreeNode 12 85 10 [1,0,6,8,9,0,4,7,0,3,2] [] [] t68422 = true := by
  dsimp only [t68422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106431_ok,t106432_ok,t106433_ok,t106434_ok]
  decide +kernel
def t68421 : CertTree := (.advance 0 2 t106430)
theorem t68421_ok : checkTreeNode 12 85 10 [1,9,6,8,0,0,4,7,0,3,2] [] [] t68421 = true := by
  dsimp only [t68421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106430_ok]
  decide +kernel
def t68420 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68420_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,4,7,0,3,2] [9] [] t68420 = true := by
  decide +kernel
def t68419 : CertTree := (.branch false t106425 [(3,t106426),(4,t106427),(5,t106428),(8,t106429)])
theorem t68419_ok : checkTreeNode 12 85 10 [1,8,6,0,0,0,4,7,0,3,2] [] [] t68419 = true := by
  dsimp only [t68419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106425_ok,t106426_ok,t106427_ok,t106428_ok,t106429_ok]
  decide +kernel
def t68418 : CertTree := (.conflictDup 6 8 8 10)
theorem t68418_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,4,8,9,3,2] [] [] t68418 = true := by
  decide +kernel
def t68417 : CertTree := (.branch false t106421 [(1,t106422),(3,t106423),(8,t106424)])
theorem t68417_ok : checkTreeNode 12 85 10 [1,0,6,0,9,7,4,8,0,3,2] [] [] t68417 = true := by
  dsimp only [t68417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106421_ok,t106422_ok,t106423_ok,t106424_ok]
  decide +kernel
def t68416 : CertTree := (.branch false t106417 [(1,t106418),(4,t106419),(8,t106420)])
theorem t68416_ok : checkTreeNode 12 85 10 [1,0,6,9,0,7,4,8,0,3,2] [] [] t68416 = true := by
  dsimp only [t68416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106417_ok,t106418_ok,t106419_ok,t106420_ok]
  decide +kernel
def t68415 : CertTree := (.advance 0 2 t106416)
theorem t68415_ok : checkTreeNode 12 85 10 [1,9,6,0,0,7,4,8,0,3,2] [] [] t68415 = true := by
  dsimp only [t68415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106416_ok]
  decide +kernel
def t68414 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68414_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,4,8,0,3,2] [9] [] t68414 = true := by
  decide +kernel
def t68413 : CertTree := (.branch false t106412 [(1,t106413),(3,t106414),(7,t106415)])
theorem t68413_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,4,0,9,3,2] [] [] t68413 = true := by
  dsimp only [t68413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106412_ok,t106413_ok,t106414_ok,t106415_ok]
  decide +kernel
def t68412 : CertTree := (.branch false t106408 [(1,t106409),(3,t106410),(8,t106411)])
theorem t68412_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,4,9,0,3,2] [] [] t68412 = true := by
  dsimp only [t68412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106408_ok,t106409_ok,t106410_ok,t106411_ok]
  decide +kernel
def t68411 : CertTree := (.conflictDup 2 4 4 6)
theorem t68411_ok : checkTreeNode 12 85 10 [1,0,6,9,8,7,4,0,0,3,2] [] [] t68411 = true := by
  decide +kernel
def t68410 : CertTree := (.conflictDup 1 3 4 6)
theorem t68410_ok : checkTreeNode 12 85 10 [1,9,6,0,8,7,4,0,0,3,2] [] [] t68410 = true := by
  decide +kernel
def t68409 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68409_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,4,0,0,3,2] [9] [] t68409 = true := by
  decide +kernel
def t68408 : CertTree := (.conflictDup 2 4 8 11)
theorem t68408_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,4,0,9,3,2] [] [] t68408 = true := by
  decide +kernel
def t68407 : CertTree := (.branch false t106404 [(1,t106405),(4,t106406),(8,t106407)])
theorem t68407_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,4,9,0,3,2] [] [] t68407 = true := by
  dsimp only [t68407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106404_ok,t106405_ok,t106406_ok,t106407_ok]
  decide +kernel
def t68406 : CertTree := (.branch false t106400 [(1,t106401),(7,t106402),(8,t106403)])
theorem t68406_ok : checkTreeNode 12 85 10 [1,0,6,8,9,7,4,0,0,3,2] [] [] t68406 = true := by
  dsimp only [t68406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106400_ok,t106401_ok,t106402_ok,t106403_ok]
  decide +kernel
def t68405 : CertTree := (.advance 0 2 t106399)
theorem t68405_ok : checkTreeNode 12 85 10 [1,9,6,8,0,7,4,0,0,3,2] [] [] t68405 = true := by
  dsimp only [t68405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106399_ok]
  decide +kernel
def t68404 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68404_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,4,0,0,3,2] [9] [] t68404 = true := by
  decide +kernel
def t68403 : CertTree := (.branch false t106394 [(3,t106395),(4,t106396),(7,t106397),(8,t106398)])
theorem t68403_ok : checkTreeNode 12 85 10 [1,8,6,0,0,7,4,0,0,3,2] [] [] t68403 = true := by
  dsimp only [t68403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106394_ok,t106395_ok,t106396_ok,t106397_ok,t106398_ok]
  decide +kernel
def t68402 : CertTree := (.conflictDup 6 8 8 11)
theorem t68402_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,4,9,8,3,2] [] [] t68402 = true := by
  decide +kernel
def t68401 : CertTree := (.conflictDup 5 7 8 11)
theorem t68401_ok : checkTreeNode 12 85 10 [1,0,6,0,7,9,4,0,8,3,2] [] [] t68401 = true := by
  decide +kernel
def t68400 : CertTree := (.branch false t106390 [(1,t106391),(5,t106392),(7,t106393)])
theorem t68400_ok : checkTreeNode 12 85 10 [1,0,6,9,7,0,4,0,8,3,2] [] [] t68400 = true := by
  dsimp only [t68400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106390_ok,t106391_ok,t106392_ok,t106393_ok]
  decide +kernel
def t68399 : CertTree := (.advance 0 2 t106389)
theorem t68399_ok : checkTreeNode 12 85 10 [1,9,6,0,7,0,4,0,8,3,2] [] [] t68399 = true := by
  dsimp only [t68399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106389_ok]
  decide +kernel
def t68398 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t68398_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,4,0,8,3,2] [9] [] t68398 = true := by
  decide +kernel
def t68397 : CertTree := (.conflictDup 6 8 8 10)
theorem t68397_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,4,8,9,3,2] [] [] t68397 = true := by
  decide +kernel
def t68396 : CertTree := (.branch false t106385 [(1,t106386),(3,t106387),(8,t106388)])
theorem t68396_ok : checkTreeNode 12 85 10 [1,0,6,0,7,9,4,8,0,3,2] [] [] t68396 = true := by
  dsimp only [t68396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106385_ok,t106386_ok,t106387_ok,t106388_ok]
  decide +kernel
def t68395 : CertTree := (.branch false t106381 [(1,t106382),(5,t106383),(8,t106384)])
theorem t68395_ok : checkTreeNode 12 85 10 [1,0,6,9,7,0,4,8,0,3,2] [] [] t68395 = true := by
  dsimp only [t68395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106381_ok,t106382_ok,t106383_ok,t106384_ok]
  decide +kernel
def t68394 : CertTree := (.advance 0 2 t106380)
theorem t68394_ok : checkTreeNode 12 85 10 [1,9,6,0,7,0,4,8,0,3,2] [] [] t68394 = true := by
  dsimp only [t68394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106380_ok]
  decide +kernel
def t68393 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68393_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,4,8,0,3,2] [9] [] t68393 = true := by
  decide +kernel
def t68392 : CertTree := (.conflictDup 5 7 8 10)
theorem t68392_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,4,0,9,3,2] [] [] t68392 = true := by
  decide +kernel
def t68391 : CertTree := (.branch false t106376 [(1,t106377),(3,t106378),(8,t106379)])
theorem t68391_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,4,9,0,3,2] [] [] t68391 = true := by
  dsimp only [t68391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106376_ok,t106377_ok,t106378_ok,t106379_ok]
  decide +kernel
def t68390 : CertTree := (.conflictDup 2 4 4 6)
theorem t68390_ok : checkTreeNode 12 85 10 [1,0,6,9,7,8,4,0,0,3,2] [] [] t68390 = true := by
  decide +kernel
def t68389 : CertTree := (.conflictDup 1 3 4 6)
theorem t68389_ok : checkTreeNode 12 85 10 [1,9,6,0,7,8,4,0,0,3,2] [] [] t68389 = true := by
  decide +kernel
def t68388 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68388_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,4,0,0,3,2] [9] [] t68388 = true := by
  decide +kernel
def t68387 : CertTree := (.conflictDup 2 4 8 11)
theorem t68387_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,4,0,9,3,2] [] [] t68387 = true := by
  decide +kernel
def t68386 : CertTree := (.branch false t106372 [(1,t106373),(5,t106374),(8,t106375)])
theorem t68386_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,4,9,0,3,2] [] [] t68386 = true := by
  dsimp only [t68386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106372_ok,t106373_ok,t106374_ok,t106375_ok]
  decide +kernel
def t68385 : CertTree := (.dual 10000 [(106,p 0x5d72d0716830b414420821031e3882),(639,p 0x175cb41c420c2105162882),(851,p 0x5d121070e1882),(106,p 0x25290a1082)] [])
theorem t68385_ok : checkTreeNode 12 85 10 [1,0,6,8,7,9,4,0,0,3,2] [] [] t68385 = true := by
  decide +kernel
def t68384 : CertTree := (.conflictDup 1 3 3 5)
theorem t68384_ok : checkTreeNode 12 85 10 [1,9,6,8,7,0,4,0,0,3,2] [] [] t68384 = true := by
  decide +kernel
def t68383 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t68383_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,4,0,0,3,2] [9] [] t68383 = true := by
  decide +kernel
def t68382 : CertTree := (.branch false t106367 [(3,t106368),(5,t106369),(7,t106370),(8,t106371)])
theorem t68382_ok : checkTreeNode 12 85 10 [1,8,6,0,7,0,4,0,0,3,2] [] [] t68382 = true := by
  dsimp only [t68382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106367_ok,t106368_ok,t106369_ok,t106370_ok,t106371_ok]
  decide +kernel
def t36725 : CertTree := (.conflictDup 6 8 8 11)
theorem t36725_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,8,7,3,2] [] [] t36725 = true := by
  decide +kernel
def t36724 : CertTree := (.conflictDup 5 7 8 11)
theorem t36724_ok : checkTreeNode 12 85 9 [1,0,6,0,0,8,4,0,7,3,2] [] [] t36724 = true := by
  decide +kernel
def t36723 : CertTree := (.branch false t68440 [(1,t68441),(3,t68442),(5,t68443),(7,t68444)])
theorem t36723_ok : checkTreeNode 12 85 9 [1,0,6,0,8,0,4,0,7,3,2] [] [] t36723 = true := by
  dsimp only [t36723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68440_ok,t68441_ok,t68442_ok,t68443_ok,t68444_ok]
  decide +kernel
def t36722 : CertTree := (.branch false t68435 [(1,t68436),(4,t68437),(5,t68438),(7,t68439)])
theorem t36722_ok : checkTreeNode 12 85 9 [1,0,6,8,0,0,4,0,7,3,2] [] [] t36722 = true := by
  dsimp only [t36722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68435_ok,t68436_ok,t68437_ok,t68438_ok,t68439_ok]
  decide +kernel
def t36721 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t36721_ok : checkTreeNode 12 85 9 [1,8,6,0,0,0,4,0,7,3,2] [] [] t36721 = true := by
  decide +kernel
def t36720 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t36720_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,0,7,3,2] [8] [] t36720 = true := by
  decide +kernel
def t36719 : CertTree := (.conflictDup 6 8 8 10)
theorem t36719_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,7,8,3,2] [] [] t36719 = true := by
  decide +kernel
def t36718 : CertTree := (.branch false t68430 [(1,t68431),(3,t68432),(4,t68433),(8,t68434)])
theorem t36718_ok : checkTreeNode 12 85 9 [1,0,6,0,0,8,4,7,0,3,2] [] [] t36718 = true := by
  dsimp only [t36718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68430_ok,t68431_ok,t68432_ok,t68433_ok,t68434_ok]
  decide +kernel
def t36717 : CertTree := (.branch false t68425 [(1,t68426),(3,t68427),(5,t68428),(8,t68429)])
theorem t36717_ok : checkTreeNode 12 85 9 [1,0,6,0,8,0,4,7,0,3,2] [] [] t36717 = true := by
  dsimp only [t36717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68425_ok,t68426_ok,t68427_ok,t68428_ok,t68429_ok]
  decide +kernel
def t36716 : CertTree := (.branch false t68420 [(1,t68421),(4,t68422),(5,t68423),(8,t68424)])
theorem t36716_ok : checkTreeNode 12 85 9 [1,0,6,8,0,0,4,7,0,3,2] [] [] t36716 = true := by
  dsimp only [t36716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68420_ok,t68421_ok,t68422_ok,t68423_ok,t68424_ok]
  decide +kernel
def t36715 : CertTree := (.advance 0 2 t68419)
theorem t36715_ok : checkTreeNode 12 85 9 [1,8,6,0,0,0,4,7,0,3,2] [] [] t36715 = true := by
  dsimp only [t36715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68419_ok]
  decide +kernel
def t36714 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36714_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,4,7,0,3,2] [8] [] t36714 = true := by
  decide +kernel
def t36713 : CertTree := (.conflictDup 5 7 8 10)
theorem t36713_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,4,0,8,3,2] [] [] t36713 = true := by
  decide +kernel
def t36712 : CertTree := (.branch false t68414 [(1,t68415),(3,t68416),(4,t68417),(8,t68418)])
theorem t36712_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,4,8,0,3,2] [] [] t36712 = true := by
  dsimp only [t36712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68414_ok,t68415_ok,t68416_ok,t68417_ok,t68418_ok]
  decide +kernel
def t36711 : CertTree := (.branch false t68409 [(1,t68410),(3,t68411),(7,t68412),(8,t68413)])
theorem t36711_ok : checkTreeNode 12 85 9 [1,0,6,0,8,7,4,0,0,3,2] [] [] t36711 = true := by
  dsimp only [t36711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68409_ok,t68410_ok,t68411_ok,t68412_ok,t68413_ok]
  decide +kernel
def t36710 : CertTree := (.branch false t68404 [(1,t68405),(4,t68406),(7,t68407),(8,t68408)])
theorem t36710_ok : checkTreeNode 12 85 9 [1,0,6,8,0,7,4,0,0,3,2] [] [] t36710 = true := by
  dsimp only [t36710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68404_ok,t68405_ok,t68406_ok,t68407_ok,t68408_ok]
  decide +kernel
def t36709 : CertTree := (.advance 0 2 t68403)
theorem t36709_ok : checkTreeNode 12 85 9 [1,8,6,0,0,7,4,0,0,3,2] [] [] t36709 = true := by
  dsimp only [t36709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68403_ok]
  decide +kernel
def t36708 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t36708_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,4,0,0,3,2] [8] [] t36708 = true := by
  decide +kernel
def t36707 : CertTree := (.branch false t68398 [(1,t68399),(3,t68400),(5,t68401),(7,t68402)])
theorem t36707_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,4,0,8,3,2] [] [] t36707 = true := by
  dsimp only [t36707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68398_ok,t68399_ok,t68400_ok,t68401_ok,t68402_ok]
  decide +kernel
def t36706 : CertTree := (.branch false t68393 [(1,t68394),(3,t68395),(5,t68396),(8,t68397)])
theorem t36706_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,4,8,0,3,2] [] [] t36706 = true := by
  dsimp only [t36706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68393_ok,t68394_ok,t68395_ok,t68396_ok,t68397_ok]
  decide +kernel
def t36705 : CertTree := (.branch false t68388 [(1,t68389),(3,t68390),(7,t68391),(8,t68392)])
theorem t36705_ok : checkTreeNode 12 85 9 [1,0,6,0,7,8,4,0,0,3,2] [] [] t36705 = true := by
  dsimp only [t36705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68388_ok,t68389_ok,t68390_ok,t68391_ok,t68392_ok]
  decide +kernel
def t36704 : CertTree := (.branch false t68383 [(1,t68384),(5,t68385),(7,t68386),(8,t68387)])
theorem t36704_ok : checkTreeNode 12 85 9 [1,0,6,8,7,0,4,0,0,3,2] [] [] t36704 = true := by
  dsimp only [t36704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68383_ok,t68384_ok,t68385_ok,t68386_ok,t68387_ok]
  decide +kernel
def t36703 : CertTree := (.advance 0 2 t68382)
theorem t36703_ok : checkTreeNode 12 85 9 [1,8,6,0,7,0,4,0,0,3,2] [] [] t36703 = true := by
  dsimp only [t36703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68382_ok]
  decide +kernel
def t36702 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36702_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,4,0,0,3,2] [8] [] t36702 = true := by
  decide +kernel
def t18545 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t18545_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,4,0,0,3,2] [7] [] t18545 = true := by
  decide +kernel
def t18544 : CertTree := (.branch false t36720 [(1,t36721),(3,t36722),(4,t36723),(5,t36724),(7,t36725)])
theorem t18544_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,4,0,7,3,2] [] [] t18544 = true := by
  dsimp only [t18544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36720_ok,t36721_ok,t36722_ok,t36723_ok,t36724_ok,t36725_ok]
  decide +kernel
def t18543 : CertTree := (.branch false t36714 [(1,t36715),(3,t36716),(4,t36717),(5,t36718),(8,t36719)])
theorem t18543_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,4,7,0,3,2] [] [] t18543 = true := by
  dsimp only [t18543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36714_ok,t36715_ok,t36716_ok,t36717_ok,t36718_ok,t36719_ok]
  decide +kernel
def t18542 : CertTree := (.branch false t36708 [(1,t36709),(3,t36710),(4,t36711),(7,t36712),(8,t36713)])
theorem t18542_ok : checkTreeNode 12 85 8 [1,0,6,0,0,7,4,0,0,3,2] [] [] t18542 = true := by
  dsimp only [t18542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36708_ok,t36709_ok,t36710_ok,t36711_ok,t36712_ok,t36713_ok]
  decide +kernel
def t18541 : CertTree := (.branch false t36702 [(1,t36703),(3,t36704),(5,t36705),(7,t36706),(8,t36707)])
theorem t18541_ok : checkTreeNode 12 85 8 [1,0,6,0,7,0,4,0,0,3,2] [] [] t18541 = true := by
  dsimp only [t18541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36702_ok,t36703_ok,t36704_ok,t36705_ok,t36706_ok,t36707_ok]
  decide +kernel
end Pure12L85
