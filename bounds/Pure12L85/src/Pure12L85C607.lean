import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210747 : CertTree := (.conflictDup 2 5 8 11)
theorem t210747_ok : checkTreeNode 12 85 17 [1,10,4,8,9,0,6,7,16,3,2] [] [] t210747 = true := by
  decide +kernel
def t210746 : CertTree := (.conflictDup 1 4 5 7)
theorem t210746_ok : checkTreeNode 12 85 17 [1,10,4,8,9,16,6,7,0,3,2] [] [] t210746 = true := by
  decide +kernel
def t210745 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t210745_ok : checkTreeNode 12 85 17 [1,10,4,8,9,0,6,7,0,3,2] [16] [] t210745 = true := by
  decide +kernel
def t209808 : CertTree := (.conflictDup 4 7 7 10)
theorem t209808_ok : checkTreeNode 12 85 16 [1,0,4,9,11,8,6,15,7,3,2] [] [] t209808 = true := by
  decide +kernel
def t209807 : CertTree := (.conflictDup 1 3 4 6)
theorem t209807_ok : checkTreeNode 12 85 16 [1,15,4,9,11,8,6,0,7,3,2] [] [] t209807 = true := by
  decide +kernel
def t209806 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t209806_ok : checkTreeNode 12 85 16 [1,0,4,9,11,8,6,0,7,3,2] [15] [] t209806 = true := by
  decide +kernel
def t209805 : CertTree := (.branch false t210745 [(5,t210746),(8,t210747)])
theorem t209805_ok : checkTreeNode 12 85 16 [1,10,4,8,9,0,6,7,0,3,2] [] [] t209805 = true := by
  dsimp only [t209805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210745_ok,t210746_ok,t210747_ok]
  decide +kernel
def t209804 : CertTree := (.conflictDup 2 4 8 10)
theorem t209804_ok : checkTreeNode 12 85 16 [1,7,4,14,9,13,6,10,15,3,2] [] [] t209804 = true := by
  decide +kernel
def t209803 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209803_ok : checkTreeNode 12 85 16 [1,7,4,14,9,13,6,10,0,3,2] [15] [] t209803 = true := by
  decide +kernel
def t209802 : CertTree := (.conflictDup 5 7 8 11)
theorem t209802_ok : checkTreeNode 12 85 16 [1,7,4,13,9,14,6,10,15,3,2] [] [] t209802 = true := by
  decide +kernel
def t209801 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209801_ok : checkTreeNode 12 85 16 [1,7,4,13,9,14,6,10,0,3,2] [15] [] t209801 = true := by
  decide +kernel
def t206452 : CertTree := (.branch false t209806 [(1,t209807),(7,t209808)])
theorem t206452_ok : checkTreeNode 12 85 15 [1,0,4,9,11,8,6,0,7,3,2] [] [] t206452 = true := by
  dsimp only [t206452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209806_ok,t209807_ok,t209808_ok]
  decide +kernel
def t206451 : CertTree := (.advance 0 3 t209805)
theorem t206451_ok : checkTreeNode 12 85 15 [1,10,4,8,9,0,6,7,0,3,2] [] [] t206451 = true := by
  dsimp only [t206451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209805_ok]
  decide +kernel
def t206450 : CertTree := (.conflictDup 5 7 8 10)
theorem t206450_ok : checkTreeNode 12 85 15 [1,8,4,0,7,11,6,10,14,3,2] [] [] t206450 = true := by
  decide +kernel
def t206449 : CertTree := (.conflictDup 0 4 5 8)
theorem t206449_ok : checkTreeNode 12 85 15 [1,8,4,14,7,11,6,10,0,3,2] [] [] t206449 = true := by
  decide +kernel
def t206448 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206448_ok : checkTreeNode 12 85 15 [1,8,4,0,7,11,6,10,0,3,2] [14] [] t206448 = true := by
  decide +kernel
def t206447 : CertTree := (.conflictDup 0 4 7 9)
theorem t206447_ok : checkTreeNode 12 85 15 [1,8,4,11,7,0,6,10,14,3,2] [] [] t206447 = true := by
  decide +kernel
def t206446 : CertTree := (.conflictDup 1 5 5 8)
theorem t206446_ok : checkTreeNode 12 85 15 [1,8,4,11,7,14,6,10,0,3,2] [] [] t206446 = true := by
  decide +kernel
def t206445 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206445_ok : checkTreeNode 12 85 15 [1,8,4,11,7,0,6,10,0,3,2] [14] [] t206445 = true := by
  decide +kernel
def t206444 : CertTree := (.conflictDup 5 7 8 11)
theorem t206444_ok : checkTreeNode 12 85 15 [1,7,4,0,9,13,6,10,14,3,2] [] [] t206444 = true := by
  decide +kernel
def t206443 : CertTree := (.branch false t209803 [(8,t209804)])
theorem t206443_ok : checkTreeNode 12 85 15 [1,7,4,14,9,13,6,10,0,3,2] [] [] t206443 = true := by
  dsimp only [t206443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209803_ok,t209804_ok]
  decide +kernel
def t206442 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206442_ok : checkTreeNode 12 85 15 [1,7,4,0,9,13,6,10,0,3,2] [14] [] t206442 = true := by
  decide +kernel
def t206441 : CertTree := (.conflictDup 2 4 8 10)
theorem t206441_ok : checkTreeNode 12 85 15 [1,7,4,13,9,0,6,10,14,3,2] [] [] t206441 = true := by
  decide +kernel
def t206440 : CertTree := (.branch false t209801 [(8,t209802)])
theorem t206440_ok : checkTreeNode 12 85 15 [1,7,4,13,9,14,6,10,0,3,2] [] [] t206440 = true := by
  dsimp only [t206440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209801_ok,t209802_ok]
  decide +kernel
def t206439 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206439_ok : checkTreeNode 12 85 15 [1,7,4,13,9,0,6,10,0,3,2] [14] [] t206439 = true := by
  decide +kernel
def t197007 : CertTree := (.conflictDup 4 7 7 10)
theorem t197007_ok : checkTreeNode 12 85 14 [1,0,4,11,9,8,6,13,7,3,2] [] [] t197007 = true := by
  decide +kernel
def t197006 : CertTree := (.conflictDup 0 2 5 7)
theorem t197006_ok : checkTreeNode 12 85 14 [1,13,4,11,9,8,6,0,7,3,2] [] [] t197006 = true := by
  decide +kernel
def t197005 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197005_ok : checkTreeNode 12 85 14 [1,0,4,11,9,8,6,0,7,3,2] [13] [] t197005 = true := by
  decide +kernel
def t197004 : CertTree := (.advance 5 7 t206452)
theorem t197004_ok : checkTreeNode 12 85 14 [1,0,4,9,11,8,6,0,7,3,2] [] [] t197004 = true := by
  dsimp only [t197004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206452_ok]
  decide +kernel
def t197003 : CertTree := (.advance 1 3 t206451)
theorem t197003_ok : checkTreeNode 12 85 14 [1,10,4,8,9,0,6,7,0,3,2] [] [] t197003 = true := by
  dsimp only [t197003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206451_ok]
  decide +kernel
def t197002 : CertTree := (.branch false t206448 [(3,t206449),(8,t206450)])
theorem t197002_ok : checkTreeNode 12 85 14 [1,8,4,0,7,11,6,10,0,3,2] [] [] t197002 = true := by
  dsimp only [t197002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206448_ok,t206449_ok,t206450_ok]
  decide +kernel
def t197001 : CertTree := (.branch false t206445 [(5,t206446),(8,t206447)])
theorem t197001_ok : checkTreeNode 12 85 14 [1,8,4,11,7,0,6,10,0,3,2] [] [] t197001 = true := by
  dsimp only [t197001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206445_ok,t206446_ok,t206447_ok]
  decide +kernel
def t197000 : CertTree := (.conflictDup 6 8 8 10)
theorem t197000_ok : checkTreeNode 12 85 14 [1,7,4,0,9,0,6,10,13,3,2] [] [] t197000 = true := by
  decide +kernel
def t196999 : CertTree := (.branch false t206442 [(3,t206443),(8,t206444)])
theorem t196999_ok : checkTreeNode 12 85 14 [1,7,4,0,9,13,6,10,0,3,2] [] [] t196999 = true := by
  dsimp only [t196999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206442_ok,t206443_ok,t206444_ok]
  decide +kernel
def t196998 : CertTree := (.branch false t206439 [(5,t206440),(8,t206441)])
theorem t196998_ok : checkTreeNode 12 85 14 [1,7,4,13,9,0,6,10,0,3,2] [] [] t196998 = true := by
  dsimp only [t196998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206439_ok,t206440_ok,t206441_ok]
  decide +kernel
def t196997 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t196997_ok : checkTreeNode 12 85 14 [1,7,4,0,9,0,6,10,0,3,2] [13] [] t196997 = true := by
  decide +kernel
def t177047 : CertTree := (.branch false t197005 [(1,t197006),(7,t197007)])
theorem t177047_ok : checkTreeNode 12 85 13 [1,0,4,11,9,8,6,0,7,3,2] [] [] t177047 = true := by
  dsimp only [t177047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197005_ok,t197006_ok,t197007_ok]
  decide +kernel
def t177046 : CertTree := (.advance 2 4 t197004)
theorem t177046_ok : checkTreeNode 12 85 13 [1,0,4,9,11,8,6,0,7,3,2] [] [] t177046 = true := by
  dsimp only [t177046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197004_ok]
  decide +kernel
def t177045 : CertTree := (.advance 6 8 t197003)
theorem t177045_ok : checkTreeNode 12 85 13 [1,10,4,8,9,0,6,7,0,3,2] [] [] t177045 = true := by
  dsimp only [t177045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197003_ok]
  decide +kernel
def t177044 : CertTree := (.conflictDup 3 6 6 9)
theorem t177044_ok : checkTreeNode 12 85 13 [1,0,4,10,7,9,6,12,8,3,2] [] [] t177044 = true := by
  decide +kernel
def t177043 : CertTree := (.conflictDup 0 2 8 11)
theorem t177043_ok : checkTreeNode 12 85 13 [1,12,4,10,7,9,6,0,8,3,2] [] [] t177043 = true := by
  decide +kernel
def t177042 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t177042_ok : checkTreeNode 12 85 13 [1,0,4,10,7,9,6,0,8,3,2] [12] [] t177042 = true := by
  decide +kernel
def t177041 : CertTree := (.advance 0 3 t197002)
theorem t177041_ok : checkTreeNode 12 85 13 [1,8,4,0,7,11,6,10,0,3,2] [] [] t177041 = true := by
  dsimp only [t177041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197002_ok]
  decide +kernel
def t177040 : CertTree := (.advance 0 3 t197001)
theorem t177040_ok : checkTreeNode 12 85 13 [1,8,4,11,7,0,6,10,0,3,2] [] [] t177040 = true := by
  dsimp only [t177040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197001_ok]
  decide +kernel
def t177039 : CertTree := (.branch false t196997 [(3,t196998),(5,t196999),(8,t197000)])
theorem t177039_ok : checkTreeNode 12 85 13 [1,7,4,0,9,0,6,10,0,3,2] [] [] t177039 = true := by
  dsimp only [t177039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196997_ok,t196998_ok,t196999_ok,t197000_ok]
  decide +kernel
def t143984 : CertTree := (.conflictDup 4 7 7 11)
theorem t143984_ok : checkTreeNode 12 85 12 [1,0,4,0,9,8,6,11,7,3,2] [] [] t143984 = true := by
  decide +kernel
def t143983 : CertTree := (.advance 8 11 t177047)
theorem t143983_ok : checkTreeNode 12 85 12 [1,0,4,11,9,8,6,0,7,3,2] [] [] t143983 = true := by
  dsimp only [t143983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177047_ok]
  decide +kernel
def t143982 : CertTree := (.conflictDup 0 2 8 11)
theorem t143982_ok : checkTreeNode 12 85 12 [1,11,4,0,9,8,6,0,7,3,2] [] [] t143982 = true := by
  decide +kernel
def t143981 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t143981_ok : checkTreeNode 12 85 12 [1,0,4,0,9,8,6,0,7,3,2] [11] [] t143981 = true := by
  decide +kernel
def t143980 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143980_ok : checkTreeNode 12 85 12 [1,0,4,9,0,8,6,11,7,3,2] [] [] t143980 = true := by
  decide +kernel
def t143979 : CertTree := (.advance 8 11 t177046)
theorem t143979_ok : checkTreeNode 12 85 12 [1,0,4,9,11,8,6,0,7,3,2] [] [] t143979 = true := by
  dsimp only [t143979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177046_ok]
  decide +kernel
def t143978 : CertTree := (.conflictDup 0 2 8 11)
theorem t143978_ok : checkTreeNode 12 85 12 [1,11,4,9,0,8,6,0,7,3,2] [] [] t143978 = true := by
  decide +kernel
def t143977 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t143977_ok : checkTreeNode 12 85 12 [1,0,4,9,0,8,6,0,7,3,2] [11] [] t143977 = true := by
  decide +kernel
def t143976 : CertTree := (.conflictDup 4 7 7 11)
theorem t143976_ok : checkTreeNode 12 85 12 [1,0,4,0,8,9,6,11,7,3,2] [] [] t143976 = true := by
  decide +kernel
def t143975 : CertTree := (.conflictDup 2 4 5 7)
theorem t143975_ok : checkTreeNode 12 85 12 [1,0,4,11,8,9,6,0,7,3,2] [] [] t143975 = true := by
  decide +kernel
def t143974 : CertTree := (.conflictDup 0 2 8 11)
theorem t143974_ok : checkTreeNode 12 85 12 [1,11,4,0,8,9,6,0,7,3,2] [] [] t143974 = true := by
  decide +kernel
def t143973 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t143973_ok : checkTreeNode 12 85 12 [1,0,4,0,8,9,6,0,7,3,2] [11] [] t143973 = true := by
  decide +kernel
def t143972 : CertTree := (.conflictDup 2 5 7 10)
theorem t143972_ok : checkTreeNode 12 85 12 [1,0,4,9,8,0,6,11,7,3,2] [] [] t143972 = true := by
  decide +kernel
def t143971 : CertTree := (.conflictDup 3 5 5 7)
theorem t143971_ok : checkTreeNode 12 85 12 [1,0,4,9,8,11,6,0,7,3,2] [] [] t143971 = true := by
  decide +kernel
def t143970 : CertTree := (.conflictDup 0 2 8 11)
theorem t143970_ok : checkTreeNode 12 85 12 [1,11,4,9,8,0,6,0,7,3,2] [] [] t143970 = true := by
  decide +kernel
def t143969 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t143969_ok : checkTreeNode 12 85 12 [1,0,4,9,8,0,6,0,7,3,2] [11] [] t143969 = true := by
  decide +kernel
def t143968 : CertTree := (.advance 2 4 t177045)
theorem t143968_ok : checkTreeNode 12 85 12 [1,10,4,8,9,0,6,7,0,3,2] [] [] t143968 = true := by
  dsimp only [t143968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177045_ok]
  decide +kernel
def t143967 : CertTree := (.branch false t177042 [(1,t177043),(7,t177044)])
theorem t143967_ok : checkTreeNode 12 85 12 [1,0,4,10,7,9,6,0,8,3,2] [] [] t143967 = true := by
  dsimp only [t143967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177042_ok,t177043_ok,t177044_ok]
  decide +kernel
def t143966 : CertTree := (.conflictDup 6 8 8 11)
theorem t143966_ok : checkTreeNode 12 85 12 [1,8,4,0,7,0,6,10,11,3,2] [] [] t143966 = true := by
  decide +kernel
def t143965 : CertTree := (.advance 1 3 t177041)
theorem t143965_ok : checkTreeNode 12 85 12 [1,8,4,0,7,11,6,10,0,3,2] [] [] t143965 = true := by
  dsimp only [t143965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177041_ok]
  decide +kernel
def t143964 : CertTree := (.advance 1 3 t177040)
theorem t143964_ok : checkTreeNode 12 85 12 [1,8,4,11,7,0,6,10,0,3,2] [] [] t143964 = true := by
  dsimp only [t143964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177040_ok]
  decide +kernel
def t143963 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143963_ok : checkTreeNode 12 85 12 [1,8,4,0,7,0,6,10,0,3,2] [11] [] t143963 = true := by
  decide +kernel
def t143962 : CertTree := (.conflictDup 5 7 8 11)
theorem t143962_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,6,0,11,3,2] [] [] t143962 = true := by
  decide +kernel
def t143961 : CertTree := (.conflictDup 4 6 6 8)
theorem t143961_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,6,11,0,3,2] [] [] t143961 = true := by
  decide +kernel
def t143960 : CertTree := (.conflictDup 1 4 4 7)
theorem t143960_ok : checkTreeNode 12 85 12 [1,8,4,11,7,10,6,0,0,3,2] [] [] t143960 = true := by
  decide +kernel
def t143959 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t143959_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,6,0,0,3,2] [11] [] t143959 = true := by
  decide +kernel
def t143958 : CertTree := (.advance 0 3 t177039)
theorem t143958_ok : checkTreeNode 12 85 12 [1,7,4,0,9,0,6,10,0,3,2] [] [] t143958 = true := by
  dsimp only [t143958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177039_ok]
  decide +kernel
def t105032 : CertTree := (.branch false t143981 [(1,t143982),(3,t143983),(7,t143984)])
theorem t105032_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,6,0,7,3,2] [] [] t105032 = true := by
  dsimp only [t105032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143981_ok,t143982_ok,t143983_ok,t143984_ok]
  decide +kernel
def t105031 : CertTree := (.branch false t143977 [(1,t143978),(4,t143979),(7,t143980)])
theorem t105031_ok : checkTreeNode 12 85 11 [1,0,4,9,0,8,6,0,7,3,2] [] [] t105031 = true := by
  dsimp only [t105031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143977_ok,t143978_ok,t143979_ok,t143980_ok]
  decide +kernel
def t105030 : CertTree := (.branch false t143973 [(1,t143974),(3,t143975),(7,t143976)])
theorem t105030_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,6,0,7,3,2] [] [] t105030 = true := by
  dsimp only [t105030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143973_ok,t143974_ok,t143975_ok,t143976_ok]
  decide +kernel
def t105029 : CertTree := (.branch false t143969 [(1,t143970),(5,t143971),(7,t143972)])
theorem t105029_ok : checkTreeNode 12 85 11 [1,0,4,9,8,0,6,0,7,3,2] [] [] t105029 = true := by
  dsimp only [t105029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143969_ok,t143970_ok,t143971_ok,t143972_ok]
  decide +kernel
def t105028 : CertTree := (.conflictDup 6 8 8 10)
theorem t105028_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,6,7,10,3,2] [] [] t105028 = true := by
  decide +kernel
def t105027 : CertTree := (.conflictDup 2 4 5 7)
theorem t105027_ok : checkTreeNode 12 85 11 [1,0,4,10,9,8,6,7,0,3,2] [] [] t105027 = true := by
  decide +kernel
def t105026 : CertTree := (.conflictDup 1 3 5 7)
theorem t105026_ok : checkTreeNode 12 85 11 [1,10,4,0,9,8,6,7,0,3,2] [] [] t105026 = true := by
  decide +kernel
def t105025 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105025_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,6,7,0,3,2] [10] [] t105025 = true := by
  decide +kernel
def t105024 : CertTree := (.conflictDup 5 7 8 11)
theorem t105024_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,6,7,10,3,2] [] [] t105024 = true := by
  decide +kernel
def t105023 : CertTree := (.conflictDup 2 5 5 8)
theorem t105023_ok : checkTreeNode 12 85 11 [1,0,4,10,8,9,6,7,0,3,2] [] [] t105023 = true := by
  decide +kernel
def t105022 : CertTree := (.conflictDup 0 3 5 7)
theorem t105022_ok : checkTreeNode 12 85 11 [1,10,4,0,8,9,6,7,0,3,2] [] [] t105022 = true := by
  decide +kernel
def t105021 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105021_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,6,7,0,3,2] [10] [] t105021 = true := by
  decide +kernel
def t105020 : CertTree := (.conflictDup 5 7 8 11)
theorem t105020_ok : checkTreeNode 12 85 11 [1,0,4,8,0,9,6,7,10,3,2] [] [] t105020 = true := by
  decide +kernel
def t105019 : CertTree := (.conflictDup 2 5 5 8)
theorem t105019_ok : checkTreeNode 12 85 11 [1,0,4,8,10,9,6,7,0,3,2] [] [] t105019 = true := by
  decide +kernel
def t105018 : CertTree := (.conflictDup 1 4 5 8)
theorem t105018_ok : checkTreeNode 12 85 11 [1,10,4,8,0,9,6,7,0,3,2] [] [] t105018 = true := by
  decide +kernel
def t105017 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105017_ok : checkTreeNode 12 85 11 [1,0,4,8,0,9,6,7,0,3,2] [10] [] t105017 = true := by
  decide +kernel
def t105016 : CertTree := (.conflictDup 6 8 8 10)
theorem t105016_ok : checkTreeNode 12 85 11 [1,0,4,8,9,0,6,7,10,3,2] [] [] t105016 = true := by
  decide +kernel
def t105015 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t105015_ok : checkTreeNode 12 85 11 [1,0,4,8,9,10,6,7,0,3,2] [] [] t105015 = true := by
  decide +kernel
def t105014 : CertTree := (.advance 0 2 t143968)
theorem t105014_ok : checkTreeNode 12 85 11 [1,10,4,8,9,0,6,7,0,3,2] [] [] t105014 = true := by
  dsimp only [t105014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143968_ok]
  decide +kernel
def t105013 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t105013_ok : checkTreeNode 12 85 11 [1,0,4,8,9,0,6,7,0,3,2] [10] [] t105013 = true := by
  decide +kernel
def t105012 : CertTree := (.conflictDup 5 7 8 10)
theorem t105012_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,6,8,10,3,2] [] [] t105012 = true := by
  decide +kernel
def t105011 : CertTree := (.conflictDup 2 4 6 8)
theorem t105011_ok : checkTreeNode 12 85 11 [1,0,4,10,9,7,6,8,0,3,2] [] [] t105011 = true := by
  decide +kernel
def t105010 : CertTree := (.conflictDup 1 3 6 8)
theorem t105010_ok : checkTreeNode 12 85 11 [1,10,4,0,9,7,6,8,0,3,2] [] [] t105010 = true := by
  decide +kernel
def t105009 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105009_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,6,8,0,3,2] [10] [] t105009 = true := by
  decide +kernel
def t105008 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t105008_ok : checkTreeNode 12 85 11 [1,0,4,0,8,7,6,10,9,3,2] [] [] t105008 = true := by
  decide +kernel
def t105007 : CertTree := (.conflictDup 2 4 8 11)
theorem t105007_ok : checkTreeNode 12 85 11 [1,0,4,10,8,7,6,0,9,3,2] [] [] t105007 = true := by
  decide +kernel
def t105006 : CertTree := (.conflictDup 1 3 8 11)
theorem t105006_ok : checkTreeNode 12 85 11 [1,10,4,0,8,7,6,0,9,3,2] [] [] t105006 = true := by
  decide +kernel
def t105005 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t105005_ok : checkTreeNode 12 85 11 [1,0,4,0,8,7,6,0,9,3,2] [10] [] t105005 = true := by
  decide +kernel
def t105004 : CertTree := (.conflictDup 6 8 8 11)
theorem t105004_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,6,9,10,3,2] [] [] t105004 = true := by
  decide +kernel
def t105003 : CertTree := (.conflictDup 2 5 5 8)
theorem t105003_ok : checkTreeNode 12 85 11 [1,0,4,8,10,7,6,9,0,3,2] [] [] t105003 = true := by
  decide +kernel
def t105002 : CertTree := (.conflictDup 0 3 6 8)
theorem t105002_ok : checkTreeNode 12 85 11 [1,10,4,8,0,7,6,9,0,3,2] [] [] t105002 = true := by
  decide +kernel
def t105001 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105001_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,6,9,0,3,2] [10] [] t105001 = true := by
  decide +kernel
def t105000 : CertTree := (.conflictDup 5 7 8 10)
theorem t105000_ok : checkTreeNode 12 85 11 [1,0,4,8,9,7,6,0,10,3,2] [] [] t105000 = true := by
  decide +kernel
def t104999 : CertTree := (.conflictDup 4 6 6 8)
theorem t104999_ok : checkTreeNode 12 85 11 [1,0,4,8,9,7,6,10,0,3,2] [] [] t104999 = true := by
  decide +kernel
def t104998 : CertTree := (.conflictDup 1 4 4 7)
theorem t104998_ok : checkTreeNode 12 85 11 [1,10,4,8,9,7,6,0,0,3,2] [] [] t104998 = true := by
  decide +kernel
def t104997 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t104997_ok : checkTreeNode 12 85 11 [1,0,4,8,9,7,6,0,0,3,2] [10] [] t104997 = true := by
  decide +kernel
def t104996 : CertTree := (.conflictDup 4 6 6 8)
theorem t104996_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,6,10,8,3,2] [] [] t104996 = true := by
  decide +kernel
def t104995 : CertTree := (.advance 8 10 t143967)
theorem t104995_ok : checkTreeNode 12 85 11 [1,0,4,10,7,9,6,0,8,3,2] [] [] t104995 = true := by
  dsimp only [t104995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143967_ok]
  decide +kernel
def t104994 : CertTree := (.conflictDup 0 2 8 10)
theorem t104994_ok : checkTreeNode 12 85 11 [1,10,4,0,7,9,6,0,8,3,2] [] [] t104994 = true := by
  decide +kernel
def t104993 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t104993_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,6,0,8,3,2] [10] [] t104993 = true := by
  decide +kernel
def t104992 : CertTree := (.conflictDup 5 7 8 11)
theorem t104992_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,6,8,10,3,2] [] [] t104992 = true := by
  decide +kernel
def t104991 : CertTree := (.conflictDup 2 4 6 8)
theorem t104991_ok : checkTreeNode 12 85 11 [1,0,4,10,7,9,6,8,0,3,2] [] [] t104991 = true := by
  decide +kernel
def t104990 : CertTree := (.conflictDup 1 3 6 8)
theorem t104990_ok : checkTreeNode 12 85 11 [1,10,4,0,7,9,6,8,0,3,2] [] [] t104990 = true := by
  decide +kernel
def t104989 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104989_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,6,8,0,3,2] [10] [] t104989 = true := by
  decide +kernel
def t104988 : CertTree := (.conflictDup 2 4 8 10)
theorem t104988_ok : checkTreeNode 12 85 11 [1,0,4,9,7,0,6,8,10,3,2] [] [] t104988 = true := by
  decide +kernel
def t104987 : CertTree := (.conflictDup 3 5 5 7)
theorem t104987_ok : checkTreeNode 12 85 11 [1,0,4,9,7,10,6,8,0,3,2] [] [] t104987 = true := by
  decide +kernel
def t104986 : CertTree := (.conflictDup 1 3 6 8)
theorem t104986_ok : checkTreeNode 12 85 11 [1,10,4,9,7,0,6,8,0,3,2] [] [] t104986 = true := by
  decide +kernel
def t104985 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t104985_ok : checkTreeNode 12 85 11 [1,0,4,9,7,0,6,8,0,3,2] [10] [] t104985 = true := by
  decide +kernel
def t104984 : CertTree := (.conflictDup 0 3 8 10)
theorem t104984_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,6,0,10,3,2] [] [] t104984 = true := by
  decide +kernel
def t104983 : CertTree := (.branch false t143963 [(3,t143964),(5,t143965),(8,t143966)])
theorem t104983_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,6,10,0,3,2] [] [] t104983 = true := by
  dsimp only [t104983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143963_ok,t143964_ok,t143965_ok,t143966_ok]
  decide +kernel
def t104982 : CertTree := (.branch false t143959 [(3,t143960),(7,t143961),(8,t143962)])
theorem t104982_ok : checkTreeNode 12 85 11 [1,8,4,0,7,10,6,0,0,3,2] [] [] t104982 = true := by
  dsimp only [t104982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143959_ok,t143960_ok,t143961_ok,t143962_ok]
  decide +kernel
def t104981 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t104981_ok : checkTreeNode 12 85 11 [1,8,4,10,7,0,6,0,0,3,2] [] [] t104981 = true := by
  decide +kernel
def t104980 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t104980_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,6,0,0,3,2] [10] [] t104980 = true := by
  decide +kernel
def t104979 : CertTree := (.conflictDup 5 7 8 11)
theorem t104979_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,6,8,10,3,2] [] [] t104979 = true := by
  decide +kernel
def t104978 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t104978_ok : checkTreeNode 12 85 11 [1,0,4,7,10,9,6,8,0,3,2] [] [] t104978 = true := by
  decide +kernel
def t104977 : CertTree := (.conflictDup 1 3 6 8)
theorem t104977_ok : checkTreeNode 12 85 11 [1,10,4,7,0,9,6,8,0,3,2] [] [] t104977 = true := by
  decide +kernel
def t104976 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104976_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,6,8,0,3,2] [10] [] t104976 = true := by
  decide +kernel
def t104975 : CertTree := (.dual 48 [(2,p 0x4c8314398818c3162882),(3,p 0x22398a18c4122082),(3,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t104975_ok : checkTreeNode 12 85 11 [1,0,4,7,9,0,6,8,10,3,2] [] [] t104975 = true := by
  decide +kernel
def t104974 : CertTree := (.conflictDup 3 5 5 7)
theorem t104974_ok : checkTreeNode 12 85 11 [1,0,4,7,9,10,6,8,0,3,2] [] [] t104974 = true := by
  decide +kernel
def t104973 : CertTree := (.conflictDup 1 3 6 8)
theorem t104973_ok : checkTreeNode 12 85 11 [1,10,4,7,9,0,6,8,0,3,2] [] [] t104973 = true := by
  decide +kernel
def t104972 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t104972_ok : checkTreeNode 12 85 11 [1,0,4,7,9,0,6,8,0,3,2] [10] [] t104972 = true := by
  decide +kernel
def t104971 : CertTree := (.conflictDup 6 8 8 11)
theorem t104971_ok : checkTreeNode 12 85 11 [1,0,4,7,0,8,6,9,10,3,2] [] [] t104971 = true := by
  decide +kernel
def t104970 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t104970_ok : checkTreeNode 12 85 11 [1,0,4,7,10,8,6,9,0,3,2] [] [] t104970 = true := by
  decide +kernel
def t104969 : CertTree := (.conflictDup 0 3 6 8)
theorem t104969_ok : checkTreeNode 12 85 11 [1,10,4,7,0,8,6,9,0,3,2] [] [] t104969 = true := by
  decide +kernel
def t104968 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104968_ok : checkTreeNode 12 85 11 [1,0,4,7,0,8,6,9,0,3,2] [10] [] t104968 = true := by
  decide +kernel
def t104967 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t104967_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,6,0,10,3,2] [] [] t104967 = true := by
  decide +kernel
def t104966 : CertTree := (.advance 1 3 t143958)
theorem t104966_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,6,10,0,3,2] [] [] t104966 = true := by
  dsimp only [t104966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143958_ok]
  decide +kernel
def t104965 : CertTree := (.dual 10000 [(3333,p 0x5d12107122106),(3334,p 0x84202108)] [])
theorem t104965_ok : checkTreeNode 12 85 11 [1,7,4,0,9,10,6,0,0,3,2] [] [] t104965 = true := by
  decide +kernel
def t104964 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t104964_ok : checkTreeNode 12 85 11 [1,7,4,10,9,0,6,0,0,3,2] [] [] t104964 = true := by
  decide +kernel
def t104963 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t104963_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,6,0,0,3,2] [10] [] t104963 = true := by
  decide +kernel
def t67279 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t67279_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,6,9,7,3,2] [] [] t67279 = true := by
  decide +kernel
def t67278 : CertTree := (.advance 8 10 t105032)
theorem t67278_ok : checkTreeNode 12 85 10 [1,0,4,0,9,8,6,0,7,3,2] [] [] t67278 = true := by
  dsimp only [t67278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105032_ok]
  decide +kernel
def t67277 : CertTree := (.advance 8 10 t105031)
theorem t67277_ok : checkTreeNode 12 85 10 [1,0,4,9,0,8,6,0,7,3,2] [] [] t67277 = true := by
  dsimp only [t67277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105031_ok]
  decide +kernel
def t67276 : CertTree := (.conflictDup 0 2 8 10)
theorem t67276_ok : checkTreeNode 12 85 10 [1,9,4,0,0,8,6,0,7,3,2] [] [] t67276 = true := by
  decide +kernel
def t67275 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t67275_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,6,0,7,3,2] [9] [] t67275 = true := by
  decide +kernel
def t67274 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67274_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,6,9,7,3,2] [] [] t67274 = true := by
  decide +kernel
def t67273 : CertTree := (.advance 8 10 t105030)
theorem t67273_ok : checkTreeNode 12 85 10 [1,0,4,0,8,9,6,0,7,3,2] [] [] t67273 = true := by
  dsimp only [t67273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105030_ok]
  decide +kernel
def t67272 : CertTree := (.advance 8 10 t105029)
theorem t67272_ok : checkTreeNode 12 85 10 [1,0,4,9,8,0,6,0,7,3,2] [] [] t67272 = true := by
  dsimp only [t67272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105029_ok]
  decide +kernel
def t67271 : CertTree := (.conflictDup 0 2 8 10)
theorem t67271_ok : checkTreeNode 12 85 10 [1,9,4,0,8,0,6,0,7,3,2] [] [] t67271 = true := by
  decide +kernel
def t67270 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67270_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,6,0,7,3,2] [9] [] t67270 = true := by
  decide +kernel
def t67269 : CertTree := (.conflictDup 5 7 8 11)
theorem t67269_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,6,7,9,3,2] [] [] t67269 = true := by
  decide +kernel
def t67268 : CertTree := (.branch false t105025 [(1,t105026),(3,t105027),(8,t105028)])
theorem t67268_ok : checkTreeNode 12 85 10 [1,0,4,0,9,8,6,7,0,3,2] [] [] t67268 = true := by
  dsimp only [t67268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105025_ok,t105026_ok,t105027_ok,t105028_ok]
  decide +kernel
def t67267 : CertTree := (.conflictDup 2 4 6 8)
theorem t67267_ok : checkTreeNode 12 85 10 [1,0,4,9,0,8,6,7,0,3,2] [] [] t67267 = true := by
  decide +kernel
def t67266 : CertTree := (.conflictDup 1 3 6 8)
theorem t67266_ok : checkTreeNode 12 85 10 [1,9,4,0,0,8,6,7,0,3,2] [] [] t67266 = true := by
  decide +kernel
def t67265 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t67265_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,6,7,0,3,2] [9] [] t67265 = true := by
  decide +kernel
def t67264 : CertTree := (.dual 16 [(2,p 0x88e628d1483122082),(1,p 0x1e318a14840e1882)] [])
theorem t67264_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,6,7,9,3,2] [] [] t67264 = true := by
  decide +kernel
def t67263 : CertTree := (.branch false t105021 [(1,t105022),(3,t105023),(8,t105024)])
theorem t67263_ok : checkTreeNode 12 85 10 [1,0,4,0,8,9,6,7,0,3,2] [] [] t67263 = true := by
  dsimp only [t67263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105021_ok,t105022_ok,t105023_ok,t105024_ok]
  decide +kernel
def t67262 : CertTree := (.conflictDup 2 4 6 8)
theorem t67262_ok : checkTreeNode 12 85 10 [1,0,4,9,8,0,6,7,0,3,2] [] [] t67262 = true := by
  decide +kernel
def t67261 : CertTree := (.conflictDup 1 3 6 8)
theorem t67261_ok : checkTreeNode 12 85 10 [1,9,4,0,8,0,6,7,0,3,2] [] [] t67261 = true := by
  decide +kernel
def t67260 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67260_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,6,7,0,3,2] [9] [] t67260 = true := by
  decide +kernel
def t67259 : CertTree := (.conflictDup 2 4 8 10)
theorem t67259_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,6,7,9,3,2] [] [] t67259 = true := by
  decide +kernel
def t67258 : CertTree := (.branch false t105017 [(1,t105018),(4,t105019),(8,t105020)])
theorem t67258_ok : checkTreeNode 12 85 10 [1,0,4,8,0,9,6,7,0,3,2] [] [] t67258 = true := by
  dsimp only [t67258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105017_ok,t105018_ok,t105019_ok,t105020_ok]
  decide +kernel
def t67257 : CertTree := (.branch false t105013 [(1,t105014),(5,t105015),(8,t105016)])
theorem t67257_ok : checkTreeNode 12 85 10 [1,0,4,8,9,0,6,7,0,3,2] [] [] t67257 = true := by
  dsimp only [t67257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105013_ok,t105014_ok,t105015_ok,t105016_ok]
  decide +kernel
def t67256 : CertTree := (.conflictDup 1 3 6 8)
theorem t67256_ok : checkTreeNode 12 85 10 [1,9,4,8,0,0,6,7,0,3,2] [] [] t67256 = true := by
  decide +kernel
def t67255 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67255_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,6,7,0,3,2] [9] [] t67255 = true := by
  decide +kernel
def t67254 : CertTree := (.conflictDup 6 8 8 11)
theorem t67254_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,6,8,9,3,2] [] [] t67254 = true := by
  decide +kernel
def t67253 : CertTree := (.branch false t105009 [(1,t105010),(3,t105011),(8,t105012)])
theorem t67253_ok : checkTreeNode 12 85 10 [1,0,4,0,9,7,6,8,0,3,2] [] [] t67253 = true := by
  dsimp only [t67253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105009_ok,t105010_ok,t105011_ok,t105012_ok]
  decide +kernel
def t67252 : CertTree := (.conflictDup 2 4 5 7)
theorem t67252_ok : checkTreeNode 12 85 10 [1,0,4,9,0,7,6,8,0,3,2] [] [] t67252 = true := by
  decide +kernel
def t67251 : CertTree := (.conflictDup 0 3 6 8)
theorem t67251_ok : checkTreeNode 12 85 10 [1,9,4,0,0,7,6,8,0,3,2] [] [] t67251 = true := by
  decide +kernel
def t67250 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t67250_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,6,8,0,3,2] [9] [] t67250 = true := by
  decide +kernel
def t67249 : CertTree := (.branch false t105005 [(1,t105006),(3,t105007),(7,t105008)])
theorem t67249_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,6,0,9,3,2] [] [] t67249 = true := by
  dsimp only [t67249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105005_ok,t105006_ok,t105007_ok,t105008_ok]
  decide +kernel
def t67248 : CertTree := (.conflictDup 4 6 6 8)
theorem t67248_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,6,9,0,3,2] [] [] t67248 = true := by
  decide +kernel
def t67247 : CertTree := (.conflictDup 2 4 5 7)
theorem t67247_ok : checkTreeNode 12 85 10 [1,0,4,9,8,7,6,0,0,3,2] [] [] t67247 = true := by
  decide +kernel
def t67246 : CertTree := (.conflictDup 1 3 5 7)
theorem t67246_ok : checkTreeNode 12 85 10 [1,9,4,0,8,7,6,0,0,3,2] [] [] t67246 = true := by
  decide +kernel
def t67245 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67245_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,6,0,0,3,2] [9] [] t67245 = true := by
  decide +kernel
def t67244 : CertTree := (.conflictDup 2 4 8 10)
theorem t67244_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,6,0,9,3,2] [] [] t67244 = true := by
  decide +kernel
def t67243 : CertTree := (.branch false t105001 [(1,t105002),(4,t105003),(8,t105004)])
theorem t67243_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,6,9,0,3,2] [] [] t67243 = true := by
  dsimp only [t67243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105001_ok,t105002_ok,t105003_ok,t105004_ok]
  decide +kernel
def t67242 : CertTree := (.branch false t104997 [(1,t104998),(7,t104999),(8,t105000)])
theorem t67242_ok : checkTreeNode 12 85 10 [1,0,4,8,9,7,6,0,0,3,2] [] [] t67242 = true := by
  dsimp only [t67242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104997_ok,t104998_ok,t104999_ok,t105000_ok]
  decide +kernel
def t67241 : CertTree := (.conflictDup 1 3 5 7)
theorem t67241_ok : checkTreeNode 12 85 10 [1,9,4,8,0,7,6,0,0,3,2] [] [] t67241 = true := by
  decide +kernel
def t67240 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67240_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,6,0,0,3,2] [9] [] t67240 = true := by
  decide +kernel
def t67239 : CertTree := (.dual 16 [(2,p 0x88e628d1483122082),(1,p 0x1e318a14840e1882)] [])
theorem t67239_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,6,9,8,3,2] [] [] t67239 = true := by
  decide +kernel
def t67238 : CertTree := (.branch false t104993 [(1,t104994),(3,t104995),(7,t104996)])
theorem t67238_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,6,0,8,3,2] [] [] t67238 = true := by
  dsimp only [t67238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104993_ok,t104994_ok,t104995_ok,t104996_ok]
  decide +kernel
def t67237 : CertTree := (.conflictDup 2 4 8 11)
theorem t67237_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,6,0,8,3,2] [] [] t67237 = true := by
  decide +kernel
def t67236 : CertTree := (.conflictDup 1 3 8 11)
theorem t67236_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,6,0,8,3,2] [] [] t67236 = true := by
  decide +kernel
def t67235 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67235_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,6,0,8,3,2] [9] [] t67235 = true := by
  decide +kernel
def t67234 : CertTree := (.conflictDup 6 8 8 11)
theorem t67234_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,6,8,9,3,2] [] [] t67234 = true := by
  decide +kernel
def t67233 : CertTree := (.branch false t104989 [(1,t104990),(3,t104991),(8,t104992)])
theorem t67233_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,6,8,0,3,2] [] [] t67233 = true := by
  dsimp only [t67233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104989_ok,t104990_ok,t104991_ok,t104992_ok]
  decide +kernel
def t67232 : CertTree := (.branch false t104985 [(1,t104986),(5,t104987),(8,t104988)])
theorem t67232_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,6,8,0,3,2] [] [] t67232 = true := by
  dsimp only [t67232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104985_ok,t104986_ok,t104987_ok,t104988_ok]
  decide +kernel
def t67231 : CertTree := (.conflictDup 0 3 6 8)
theorem t67231_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,6,8,0,3,2] [] [] t67231 = true := by
  decide +kernel
def t67230 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67230_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,6,8,0,3,2] [9] [] t67230 = true := by
  decide +kernel
def t67229 : CertTree := (.conflictDup 5 7 8 11)
theorem t67229_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,6,0,9,3,2] [] [] t67229 = true := by
  decide +kernel
def t67228 : CertTree := (.conflictDup 4 6 6 8)
theorem t67228_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,6,9,0,3,2] [] [] t67228 = true := by
  decide +kernel
def t67227 : CertTree := (.dual 10000 [(106,p 0x5d72d0716830b414420821031e3882),(639,p 0x175cb41c420c2105162882),(851,p 0x5d121070e1882),(106,p 0x25290a1082)] [])
theorem t67227_ok : checkTreeNode 12 85 10 [1,0,4,9,7,8,6,0,0,3,2] [] [] t67227 = true := by
  decide +kernel
def t67226 : CertTree := (.conflictDup 0 3 5 7)
theorem t67226_ok : checkTreeNode 12 85 10 [1,9,4,0,7,8,6,0,0,3,2] [] [] t67226 = true := by
  decide +kernel
def t67225 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67225_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,6,0,0,3,2] [9] [] t67225 = true := by
  decide +kernel
def t67224 : CertTree := (.conflictDup 2 4 8 10)
theorem t67224_ok : checkTreeNode 12 85 10 [1,0,4,8,7,0,6,0,9,3,2] [] [] t67224 = true := by
  decide +kernel
def t67223 : CertTree := (.conflictDup 3 5 6 8)
theorem t67223_ok : checkTreeNode 12 85 10 [1,0,4,8,7,0,6,9,0,3,2] [] [] t67223 = true := by
  decide +kernel
def t67222 : CertTree := (.conflictDup 3 5 5 7)
theorem t67222_ok : checkTreeNode 12 85 10 [1,0,4,8,7,9,6,0,0,3,2] [] [] t67222 = true := by
  decide +kernel
def t67221 : CertTree := (.dual 4 [(1,p 0x1744841c398c),(1,p 0x1344841c398c)] [])
theorem t67221_ok : checkTreeNode 12 85 10 [1,9,4,8,7,0,6,0,0,3,2] [] [] t67221 = true := by
  decide +kernel
def t67220 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t67220_ok : checkTreeNode 12 85 10 [1,0,4,8,7,0,6,0,0,3,2] [9] [] t67220 = true := by
  decide +kernel
def t67219 : CertTree := (.branch false t104980 [(3,t104981),(5,t104982),(7,t104983),(8,t104984)])
theorem t67219_ok : checkTreeNode 12 85 10 [1,8,4,0,7,0,6,0,0,3,2] [] [] t67219 = true := by
  dsimp only [t67219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104980_ok,t104981_ok,t104982_ok,t104983_ok,t104984_ok]
  decide +kernel
def t67218 : CertTree := (.conflictDup 6 8 8 11)
theorem t67218_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,6,8,9,3,2] [] [] t67218 = true := by
  decide +kernel
def t67217 : CertTree := (.branch false t104976 [(1,t104977),(4,t104978),(8,t104979)])
theorem t67217_ok : checkTreeNode 12 85 10 [1,0,4,7,0,9,6,8,0,3,2] [] [] t67217 = true := by
  dsimp only [t67217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104976_ok,t104977_ok,t104978_ok,t104979_ok]
  decide +kernel
def t67216 : CertTree := (.branch false t104972 [(1,t104973),(5,t104974),(8,t104975)])
theorem t67216_ok : checkTreeNode 12 85 10 [1,0,4,7,9,0,6,8,0,3,2] [] [] t67216 = true := by
  dsimp only [t67216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104972_ok,t104973_ok,t104974_ok,t104975_ok]
  decide +kernel
def t67215 : CertTree := (.conflictDup 0 3 6 8)
theorem t67215_ok : checkTreeNode 12 85 10 [1,9,4,7,0,0,6,8,0,3,2] [] [] t67215 = true := by
  decide +kernel
def t67214 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67214_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,6,8,0,3,2] [9] [] t67214 = true := by
  decide +kernel
def t67213 : CertTree := (.conflictDup 5 7 8 11)
theorem t67213_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,6,0,9,3,2] [] [] t67213 = true := by
  decide +kernel
def t67212 : CertTree := (.branch false t104968 [(1,t104969),(4,t104970),(8,t104971)])
theorem t67212_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,6,9,0,3,2] [] [] t67212 = true := by
  dsimp only [t67212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104968_ok,t104969_ok,t104970_ok,t104971_ok]
  decide +kernel
def t67211 : CertTree := (.dual 8 [(1,p 0xbae520e2106162882)] [])
theorem t67211_ok : checkTreeNode 12 85 10 [1,0,4,7,9,8,6,0,0,3,2] [] [] t67211 = true := by
  decide +kernel
def t67210 : CertTree := (.conflictDup 0 3 5 7)
theorem t67210_ok : checkTreeNode 12 85 10 [1,9,4,7,0,8,6,0,0,3,2] [] [] t67210 = true := by
  decide +kernel
def t67209 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67209_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,6,0,0,3,2] [9] [] t67209 = true := by
  decide +kernel
def t67208 : CertTree := (.dual 20 [(2,p 0x2e5a0e44731439881cc3162882),(1,p 0x22420e1cc60e1882)] [])
theorem t67208_ok : checkTreeNode 12 85 10 [1,0,4,7,8,0,6,0,9,3,2] [] [] t67208 = true := by
  decide +kernel
def t67207 : CertTree := (.conflictDup 3 5 6 8)
theorem t67207_ok : checkTreeNode 12 85 10 [1,0,4,7,8,0,6,9,0,3,2] [] [] t67207 = true := by
  decide +kernel
def t67206 : CertTree := (.conflictDup 3 5 5 7)
theorem t67206_ok : checkTreeNode 12 85 10 [1,0,4,7,8,9,6,0,0,3,2] [] [] t67206 = true := by
  decide +kernel
def t67205 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t67205_ok : checkTreeNode 12 85 10 [1,9,4,7,8,0,6,0,0,3,2] [] [] t67205 = true := by
  decide +kernel
def t67204 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t67204_ok : checkTreeNode 12 85 10 [1,0,4,7,8,0,6,0,0,3,2] [9] [] t67204 = true := by
  decide +kernel
def t67203 : CertTree := (.conflictDup 0 3 8 10)
theorem t67203_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,6,0,9,3,2] [] [] t67203 = true := by
  decide +kernel
def t67202 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t67202_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,6,9,0,3,2] [] [] t67202 = true := by
  decide +kernel
def t67201 : CertTree := (.dual 10000 [(3333,p 0x1744841c6922106),(3334,p 0x2108162108)] [])
theorem t67201_ok : checkTreeNode 12 85 10 [1,7,4,0,0,9,6,0,0,3,2] [] [] t67201 = true := by
  decide +kernel
def t67200 : CertTree := (.branch false t104963 [(3,t104964),(5,t104965),(7,t104966),(8,t104967)])
theorem t67200_ok : checkTreeNode 12 85 10 [1,7,4,0,9,0,6,0,0,3,2] [] [] t67200 = true := by
  dsimp only [t67200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104963_ok,t104964_ok,t104965_ok,t104966_ok,t104967_ok]
  decide +kernel
def t67199 : CertTree := (.dual 4 [(1,p 0x1744841c7962948),(1,p 0x1344841c7962948)] [])
theorem t67199_ok : checkTreeNode 12 85 10 [1,7,4,9,0,0,6,0,0,3,2] [] [] t67199 = true := by
  decide +kernel
def t67198 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t67198_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,6,0,0,3,2] [9] [] t67198 = true := by
  decide +kernel
def t36201 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36201_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,8,7,3,2] [] [] t36201 = true := by
  decide +kernel
def t36200 : CertTree := (.branch false t67275 [(1,t67276),(3,t67277),(4,t67278),(7,t67279)])
theorem t36200_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,6,0,7,3,2] [] [] t36200 = true := by
  dsimp only [t36200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67275_ok,t67276_ok,t67277_ok,t67278_ok,t67279_ok]
  decide +kernel
def t36199 : CertTree := (.branch false t67270 [(1,t67271),(3,t67272),(5,t67273),(7,t67274)])
theorem t36199_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,6,0,7,3,2] [] [] t36199 = true := by
  dsimp only [t36199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67270_ok,t67271_ok,t67272_ok,t67273_ok,t67274_ok]
  decide +kernel
def t36198 : CertTree := (.conflictDup 2 4 8 11)
theorem t36198_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,6,0,7,3,2] [] [] t36198 = true := by
  decide +kernel
def t36197 : CertTree := (.conflictDup 1 3 8 11)
theorem t36197_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,6,0,7,3,2] [] [] t36197 = true := by
  decide +kernel
def t36196 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t36196_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,0,7,3,2] [8] [] t36196 = true := by
  decide +kernel
def t36195 : CertTree := (.conflictDup 6 8 8 11)
theorem t36195_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,7,8,3,2] [] [] t36195 = true := by
  decide +kernel
def t36194 : CertTree := (.branch false t67265 [(1,t67266),(3,t67267),(4,t67268),(8,t67269)])
theorem t36194_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,6,7,0,3,2] [] [] t36194 = true := by
  dsimp only [t36194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67265_ok,t67266_ok,t67267_ok,t67268_ok,t67269_ok]
  decide +kernel
def t36193 : CertTree := (.branch false t67260 [(1,t67261),(3,t67262),(5,t67263),(8,t67264)])
theorem t36193_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,6,7,0,3,2] [] [] t36193 = true := by
  dsimp only [t36193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67260_ok,t67261_ok,t67262_ok,t67263_ok,t67264_ok]
  decide +kernel
def t36192 : CertTree := (.branch false t67255 [(1,t67256),(4,t67257),(5,t67258),(8,t67259)])
theorem t36192_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,6,7,0,3,2] [] [] t36192 = true := by
  dsimp only [t36192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67255_ok,t67256_ok,t67257_ok,t67258_ok,t67259_ok]
  decide +kernel
def t36191 : CertTree := (.conflictDup 0 3 6 8)
theorem t36191_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,6,7,0,3,2] [] [] t36191 = true := by
  decide +kernel
def t36190 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36190_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,7,0,3,2] [8] [] t36190 = true := by
  decide +kernel
def t36189 : CertTree := (.conflictDup 5 7 8 11)
theorem t36189_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,6,0,8,3,2] [] [] t36189 = true := by
  decide +kernel
def t36188 : CertTree := (.branch false t67250 [(1,t67251),(3,t67252),(4,t67253),(8,t67254)])
theorem t36188_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,6,8,0,3,2] [] [] t36188 = true := by
  dsimp only [t36188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67250_ok,t67251_ok,t67252_ok,t67253_ok,t67254_ok]
  decide +kernel
def t36187 : CertTree := (.branch false t67245 [(1,t67246),(3,t67247),(7,t67248),(8,t67249)])
theorem t36187_ok : checkTreeNode 12 85 9 [1,0,4,0,8,7,6,0,0,3,2] [] [] t36187 = true := by
  dsimp only [t36187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67245_ok,t67246_ok,t67247_ok,t67248_ok,t67249_ok]
  decide +kernel
def t36186 : CertTree := (.branch false t67240 [(1,t67241),(4,t67242),(7,t67243),(8,t67244)])
theorem t36186_ok : checkTreeNode 12 85 9 [1,0,4,8,0,7,6,0,0,3,2] [] [] t36186 = true := by
  dsimp only [t36186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67240_ok,t67241_ok,t67242_ok,t67243_ok,t67244_ok]
  decide +kernel
def t36185 : CertTree := (.conflictDup 0 3 5 7)
theorem t36185_ok : checkTreeNode 12 85 9 [1,8,4,0,0,7,6,0,0,3,2] [] [] t36185 = true := by
  decide +kernel
def t36184 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t36184_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,6,0,0,3,2] [8] [] t36184 = true := by
  decide +kernel
def t36183 : CertTree := (.branch false t67235 [(1,t67236),(3,t67237),(5,t67238),(7,t67239)])
theorem t36183_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,6,0,8,3,2] [] [] t36183 = true := by
  dsimp only [t36183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67235_ok,t67236_ok,t67237_ok,t67238_ok,t67239_ok]
  decide +kernel
def t36182 : CertTree := (.branch false t67230 [(1,t67231),(3,t67232),(5,t67233),(8,t67234)])
theorem t36182_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,6,8,0,3,2] [] [] t36182 = true := by
  dsimp only [t36182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67230_ok,t67231_ok,t67232_ok,t67233_ok,t67234_ok]
  decide +kernel
def t36181 : CertTree := (.branch false t67225 [(1,t67226),(3,t67227),(7,t67228),(8,t67229)])
theorem t36181_ok : checkTreeNode 12 85 9 [1,0,4,0,7,8,6,0,0,3,2] [] [] t36181 = true := by
  dsimp only [t36181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67225_ok,t67226_ok,t67227_ok,t67228_ok,t67229_ok]
  decide +kernel
def t36180 : CertTree := (.branch false t67220 [(1,t67221),(5,t67222),(7,t67223),(8,t67224)])
theorem t36180_ok : checkTreeNode 12 85 9 [1,0,4,8,7,0,6,0,0,3,2] [] [] t36180 = true := by
  dsimp only [t36180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67220_ok,t67221_ok,t67222_ok,t67223_ok,t67224_ok]
  decide +kernel
def t36179 : CertTree := (.advance 0 2 t67219)
theorem t36179_ok : checkTreeNode 12 85 9 [1,8,4,0,7,0,6,0,0,3,2] [] [] t36179 = true := by
  dsimp only [t36179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67219_ok]
  decide +kernel
def t36178 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36178_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,6,0,0,3,2] [8] [] t36178 = true := by
  decide +kernel
def t36177 : CertTree := (.conflictDup 2 4 8 10)
theorem t36177_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,6,0,8,3,2] [] [] t36177 = true := by
  decide +kernel
def t36176 : CertTree := (.branch false t67214 [(1,t67215),(4,t67216),(5,t67217),(8,t67218)])
theorem t36176_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,6,8,0,3,2] [] [] t36176 = true := by
  dsimp only [t36176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67214_ok,t67215_ok,t67216_ok,t67217_ok,t67218_ok]
  decide +kernel
def t36175 : CertTree := (.branch false t67209 [(1,t67210),(4,t67211),(7,t67212),(8,t67213)])
theorem t36175_ok : checkTreeNode 12 85 9 [1,0,4,7,0,8,6,0,0,3,2] [] [] t36175 = true := by
  dsimp only [t36175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67209_ok,t67210_ok,t67211_ok,t67212_ok,t67213_ok]
  decide +kernel
def t36174 : CertTree := (.branch false t67204 [(1,t67205),(5,t67206),(7,t67207),(8,t67208)])
theorem t36174_ok : checkTreeNode 12 85 9 [1,0,4,7,8,0,6,0,0,3,2] [] [] t36174 = true := by
  dsimp only [t36174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67204_ok,t67205_ok,t67206_ok,t67207_ok,t67208_ok]
  decide +kernel
def t36173 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t36173_ok : checkTreeNode 12 85 9 [1,8,4,7,0,0,6,0,0,3,2] [] [] t36173 = true := by
  decide +kernel
def t36172 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36172_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,6,0,0,3,2] [8] [] t36172 = true := by
  decide +kernel
def t36171 : CertTree := (.branch false t67198 [(3,t67199),(4,t67200),(5,t67201),(7,t67202),(8,t67203)])
theorem t36171_ok : checkTreeNode 12 85 9 [1,7,4,0,0,0,6,0,0,3,2] [] [] t36171 = true := by
  dsimp only [t36171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67198_ok,t67199_ok,t67200_ok,t67201_ok,t67202_ok,t67203_ok]
  decide +kernel
def t18393 : CertTree := (.branch false t36196 [(1,t36197),(3,t36198),(4,t36199),(5,t36200),(7,t36201)])
theorem t18393_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,0,7,3,2] [] [] t18393 = true := by
  dsimp only [t18393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36196_ok,t36197_ok,t36198_ok,t36199_ok,t36200_ok,t36201_ok]
  decide +kernel
def t18392 : CertTree := (.branch false t36190 [(1,t36191),(3,t36192),(4,t36193),(5,t36194),(8,t36195)])
theorem t18392_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,7,0,3,2] [] [] t18392 = true := by
  dsimp only [t18392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36190_ok,t36191_ok,t36192_ok,t36193_ok,t36194_ok,t36195_ok]
  decide +kernel
def t18391 : CertTree := (.branch false t36184 [(1,t36185),(3,t36186),(4,t36187),(7,t36188),(8,t36189)])
theorem t18391_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,6,0,0,3,2] [] [] t18391 = true := by
  dsimp only [t18391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36184_ok,t36185_ok,t36186_ok,t36187_ok,t36188_ok,t36189_ok]
  decide +kernel
def t18390 : CertTree := (.branch false t36178 [(1,t36179),(3,t36180),(5,t36181),(7,t36182),(8,t36183)])
theorem t18390_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,6,0,0,3,2] [] [] t18390 = true := by
  dsimp only [t18390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36178_ok,t36179_ok,t36180_ok,t36181_ok,t36182_ok,t36183_ok]
  decide +kernel
def t18389 : CertTree := (.branch false t36172 [(1,t36173),(4,t36174),(5,t36175),(7,t36176),(8,t36177)])
theorem t18389_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,6,0,0,3,2] [] [] t18389 = true := by
  dsimp only [t18389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36172_ok,t36173_ok,t36174_ok,t36175_ok,t36176_ok,t36177_ok]
  decide +kernel
def t18388 : CertTree := (.advance 0 2 t36171)
theorem t18388_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,6,0,0,3,2] [] [] t18388 = true := by
  dsimp only [t18388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36171_ok]
  decide +kernel
def t18387 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t18387_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,0,0,3,2] [7] [] t18387 = true := by
  decide +kernel
def t8609 : CertTree := (.branch false t18387 [(1,t18388),(3,t18389),(4,t18390),(5,t18391),(7,t18392),(8,t18393)])
theorem t8609_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,6,0,0,3,2] [] [] t8609 = true := by
  dsimp only [t8609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18387_ok,t18388_ok,t18389_ok,t18390_ok,t18391_ok,t18392_ok,t18393_ok]
  decide +kernel
end Pure12L85
